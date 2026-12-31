import SeamOrder
import RevisionDisk

/-!
The two seams in Proposition 4.4, measured in the counter units of §4.3.

The cyclic calculation uses the multiplicity of each rim label in
the actual joined face table. The triangular calculation uses the
corner increments of the stacked filling rule. The final two statements
apply to any face-trace representation with those seam degree multisets.
-/

namespace Recognition.SeamExamples
open PlanarDegrees.Frontier PlanarDegrees.Topology
open RevisionDisk SeamOrder

/-- Host degrees of the cyclic seam in the paired realization. -/
def cycleDegrees {b : Nat} [NeZero b] (x : Cycle.Bits b) :=
  (Finset.univ : Cycle.Bits b).val.map fun i =>
    (Cycle.names x xᶜ).count (false,Cycle.V.ring 0 i)

def charges (ds : Multiset Nat) := (ds.map cost).sum

theorem cycle_fee {b : Nat} [NeZero b] (hb : 5 ≤ b) (x : Cycle.Bits b) :
    cycleDegrees x = Multiset.replicate b 8 ∧
    charges (cycleDegrees x) = 4*b ∧ 4*b ≤ 4*(Cycle.target b).card.sqrt := by
  have each (i : ZMod b) : (Cycle.names x xᶜ).count (false,Cycle.V.ring 0 i) = 8 := by
    have h := Cycle.rim_degree hb x i
    have g := Cycle.rim_degree hb xᶜ i
    simp [Cycle.deg,Cycle.bit] at h g
    rw [Cycle.count_rim]
    split_ifs at h g <;> omega
  have all : cycleDegrees x = Multiset.replicate b 8 := by
    simp [cycleDegrees,each,ZMod.card]
  refine ⟨all,?_,Nat.mul_le_mul_left _ ?_⟩
  · rw [all]
    simp [charges,show cost 8 = 4 by decide,Nat.mul_comm]
  · rw [Cycle.target_card hb]
    exact Nat.le_sqrt.mpr (by nlinarith)

/-- A matched pair has the same corner increments on each side. -/
def triangleDegrees (p r : Nat) :=
  seam (quota (2*r*p)) (quota (2*r*p))

theorem triangle_fee (p r : Nat) :
    charges (triangleDegrees p r) ≤ 3 * cost (target p r).card ∧
    3 * cost (target p r).card ≤ 9 * ((target p r).card.sqrt+1) := by
  let n := (target p r).card
  have lim : 8*r*p + 2 ≤ n := by
    simp only [n,target_size]
    nlinarith
  have mins : 2*r*p = 0 ∨ 8 ≤ n := by
    rw [Nat.mul_assoc] at *
    by_cases h : r*p = 0
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have cap (x) (hx : x ≤ n) : cost x ≤ cost n := by
    have ha := (Nat.le_log2 (n := x+1) (by omega)).mp (Nat.le_refl _)
    have hh := (Nat.le_log2 (n := n+1) (by omega)).mpr (Nat.le_trans ha (by omega))
    unfold cost
    omega
  constructor
  · let m := 2*r*p
    have first : 2+2*m+2*m ≤ n := by dsimp [m]; nlinarith
    have second : 2+m+m ≤ n := by omega
    have third : 2+(if m=0 then 0 else 3)+(if m=0 then 0 else 3) ≤ n := by split <;> omega
    have a := cap _ first
    have b := cap _ second
    have c := cap _ third
    change charges (seam (quota m) (quota m)) ≤ 3 * cost n
    simp only [charges,seam,quota,Multiset.map_coe,Multiset.sum_coe,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · have h := cost_square n
    have hs := Nat.lt_succ_sqrt n
    change 3 * cost n ≤ 9 * (n.sqrt+1)
    nlinarith

variable {v f : Nat}

/-- The seam degree multiset of a given formal face trace. -/
def degrees (C : ClosedTrace v f) (S : Finset Nat) :=
  S.val.map (simpleDegree C.ledger.sealed)

/-- An order through the selected cut with separate bounds at the
specified cut and at arbitrary intermediate cuts. -/
def Through (C : ClosedTrace v f) (part : Face → Bool) (k K : Nat) : Prop :=
  ∃ L R : List Face,
    L.Perm ((List.ofFn C.faces).filter part) ∧
    R.Perm ((List.ofFn C.faces).filter (fun F => !part F)) ∧
    (L ++ R).Perm (List.ofFn C.faces) ∧ Short L k ∧
    ∀ read todo : List Face, L ++ R = read ++ todo → Short read K

private theorem enlarge {a b : Nat} {read : List Face}
    (h : Short read a) (le : a ≤ b) : Short read b := by
  obtain ⟨s,ok,h,bs,cov,len⟩ := h
  exact ⟨s,ok,h.trans le,bs,cov,by omega⟩

private theorem via (oracle : SeparatorInput.WeightedPlanarSeparator)
    (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (part : Face → Bool) (S : Finset Nat) (sep : Separates (List.ofFn C.faces) part S)
    (k : Nat) (cut : charges (degrees C S) ≤ k)
    (small : k ≤ 9*((v+1).sqrt+1)) :
    Through C part k (229*((v+1).sqrt+1)) := by
  obtain ⟨L,R,l,r,perm,a,d⟩ := prescribed oracle C terminal part S sep
  have fee_le : fee C S ≤ k := by
    simpa only [fee,charges,degrees,Finset.sum_eq_multiset_sum,Multiset.map_map,
      Function.comp_def] using cut
  refine ⟨L,R,l,r,perm,enlarge a fee_le,?_⟩
  intro read todo eq
  apply enlarge (d read todo eq)
  have m : (220^2 * (v+1)).sqrt < 220 * ((v+1).sqrt + 1) :=
    Nat.sqrt_lt.mpr (by nlinarith [Nat.lt_succ_sqrt (v+1)])
  omega

/-- Apply the general face-order result to a representation of a cyclic
pair. Here the host size and the seam counts are the cycle model's. -/
theorem cyclic {b : Nat} [NeZero b] (hb : 5 ≤ b) (x : Cycle.Bits b)
    (oracle : SeparatorInput.WeightedPlanarSeparator)
    (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (part : Face → Bool) (S : Finset Nat) (sep : Separates (List.ofFn C.faces) part S)
    (n : v+1 = (Cycle.target b).card) (rim : degrees C S = cycleDegrees x) :
    Through C part (4*b) (229*((v+1).sqrt+1)) := by
  obtain ⟨_,sum,le⟩ := cycle_fee hb x
  exact via oracle C terminal part S sep _ (by rw [rim,sum]) (by rw [n]; omega)

/-- Apply the general face-order result to a representation of a matched
stacked pair. Only the charge at the prescribed cut is logarithmic. -/
theorem triangular (p r : Nat)
    (oracle : SeparatorInput.WeightedPlanarSeparator)
    (C : ClosedTrace v f) (terminal : f+1+4 = 2*(v+1))
    (part : Face → Bool) (S : Finset Nat) (sep : Separates (List.ofFn C.faces) part S)
    (n : v+1 = (target p r).card) (rim : degrees C S = triangleDegrees p r) :
    Through C part (3*cost (v+1)) (229*((v+1).sqrt+1)) := by
  obtain ⟨sum,le⟩ := triangle_fee p r
  exact via oracle C terminal part S sep _ (by rw [rim,n];exact sum) (by rw [n]; exact le)

end Recognition.SeamExamples
