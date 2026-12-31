import HalfBound.Core
import HalfBound.Sound

/-! Complete graphs on one, two and three high vertices. The only
possible unmatched demand occurs at a largest target. -/

namespace HalfBound
open SparseBoundary Graph

namespace Small

private theorem unroll (g : Fin (n+1) → ℕ) :
    Finset.univ.val.map g = g 0 ::ₘ Finset.univ.val.map (g ∘ Fin.succ) := by
  rw [Fin.univ_succ]
  simp [Function.comp_def]

private theorem one {a : ℕ} (even : a%2=0) : Alloc [a] := by
  refine ⟨0,a,[],[],by simp,even,by simp [units],by simp [units],
    by simp,by simp [extras],?_,Or.inl ⟨rfl, rfl⟩,?_⟩
  · simp [units]
  intro A B C T sp
  cases sp
  let w := Delay.start _ (Fan.square_cone_planar 0)
  have zero : w.d 0 = 0 := by decide +revert
  refine ⟨1,w,?_⟩
  rw [unroll,zero]
  change _ + (0 : Multiset ℕ) = _
  simp [extrasD]

private theorem pair_delivery {b : ℕ} (lo : 6 ≤ b)
    {A B C T : ℕ} (sp : Spend [(true,b-1)] A B C T) :
    Delivers (([b,b] : List ℕ) + extrasD A B C T : Multiset ℕ) := by
  generalize e : (true,b-1) = head at sp
  cases sp with
  | cons flag q ok rest =>
    cases rest
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,eq⟩ := e
    let w := Delay.start _ (Fan.square_cone_planar 1)
    have edge : w.G.adj 0 1 = true := by decide +revert
    let v := w.pay edge (by trivial) q ok true
    have zero : w.d 0 = 1 := by unfold w; decide
    have next : w.d (0 : Fin 1).succ = 1 := by unfold w; decide
    have calc0 : v.d 0 = b := by
      simp [v,Delay.pay,Pay.gain,zero,← eq]; omega
    have calc1 : v.d (0 : Fin 1).succ = b := by
      have idx : (0 : Fin 1).succ = 1 := by decide
      change w.d _ + _ = _
      rw [next]
      simp [idx,Pay.gain,← eq]; omega
    refine ⟨2,v,?_⟩
    rw [unroll,unroll]
    change _ + ((0 : Multiset ℕ) + q.rest true) = _
    have one : v.d 1 = b := calc1
    rw [show ([b,b] : Multiset ℕ) = b::ₘb::ₘ0 from rfl]
    simp [Function.comp_def,calc0,one,Pay.rest]

private theorem two {a b : ℕ} (ba : b ≤ a) (lo : 6 ≤ b) (even : (a+b)%2=0) :
    Alloc [a,b] := by
  refine ⟨b,a-b,[b],[(true,b-1)],by rw [show b+(a-b)=a by omega],
    by omega,?_,?_,by simp,?_,?_,?_,fun _ _ _ _ h => pair_delivery lo h⟩
  · simp [units]; omega
  · simp [units]; omega
  · simp [extras]
  · simp [units]; omega

  · refine Or.inr (Or.inl ⟨b-1,?_,rfl⟩)
    rw [show 1+(b-1)=b by omega]
    rfl

/-- Reserve x, y, z additional units on the three edges. The edge
opposite the maximum gets only the excess over what it can absorb. -/
private theorem three {a b c : ℕ} (ba : b ≤ a) (cb : c ≤ b) (lo : 6 ≤ c)
    (even : (a+b+c)%2=0) : Alloc [a,b,c] := by
  let D := a+2-(b+c)
  let z := (b+c+D-a-2)/2
  let x := b-2-z
  let y := c-2-z
  have DD : D % 2 = 0 := by unfold D; omega
  have B : 2+x+z=b := by unfold x z D; omega
  have C : 2+y+z=c := by unfold y z D; omega
  have A : 2+x+y+D=a := by unfold x y z D; omega
  have nonzero : D>0 → z=0 := by unfold z D; omega
  have tr := ((Trace.start.ab x).ac y).bc z
  refine ⟨2+x+y,D,[b,c],[(true,z),(true,y),(true,x)],by rw [A],DD,
    ?_,?_,by simp,?_,?_,?_,?_⟩
  · intro h; simp [units,nonzero h]; omega
  · intro h; simp [units,nonzero h]; omega
  · simp [extras]
  · simp [units]; omega
  · refine Or.inr (Or.inr ⟨_,_,_,_,_,_,_,tr,?_⟩)
    rw [B,C]
    rfl
  intro E F G T sp
  have sol := tr.sound sp
  rw [B,C] at sol
  exact sol

end Small

/-- All nonempty short cores are covered, including residual demand. -/
theorem small {h : List ℕ} (hs : h.Pairwise (· ≥ ·)) (lo : ∀ x ∈ h, 6 ≤ x)
    (he : h.sum%2=0) (size : 1 ≤ h.length ∧ h.length ≤ 3) : Alloc h := by
  match h with
  | [a] => exact Small.one (by simpa using he)
  | [a,b] =>
    exact Small.two (by simpa [List.pairwise_cons] using hs) (lo b (by simp)) (by simpa using he)
  | [a,b,c] =>
    simp [List.pairwise_cons] at hs
    exact Small.three (by omega) (by omega) (lo c (by simp)) (by simpa [Nat.add_assoc] using he)
  | [] | _::_::_::_::_ => simp at size <;> omega

end HalfBound
