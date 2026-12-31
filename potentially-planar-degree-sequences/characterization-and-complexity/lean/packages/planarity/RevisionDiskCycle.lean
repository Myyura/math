import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
The odd boundary of Proposition 4.4. A turn acts on boundary **edges**,
where edge i joins vertices i and i+1. The induced action on vertices has
a shift by one in the orientation-reversing case.
-/
namespace Recognition.RevisionDisk.Cycle
variable {b : ℕ} [NeZero b]
abbrev Bits (b : ℕ) := Finset (ZMod b)
abbrev Turn (b : ℕ) := Bool × ZMod b

def edge (t : Turn b) (i : ZMod b) := if t.1 then t.2-i else t.2+i
def vertex (t : Turn b) (i : ZMod b) := if t.1 then t.2+1-i else t.2+i
def act (x : Bits b) (t : Turn b) : Bits b := Finset.univ.filter fun i => edge t i ∈ x
def orbit (x : Bits b) := Finset.univ.image (act x)

@[simp] theorem mem_act (x : Bits b) (t : Turn b) (i : ZMod b) :
    i ∈ act x t ↔ edge t i ∈ x := by simp [act]

theorem self_mem (x : Bits b) : x ∈ orbit x := by
  refine Finset.mem_image.mpr ⟨(false,0),Finset.mem_univ _,?_⟩
  ext i
  simp [edge]

theorem symmetric {x y : Bits b} (h : x ∈ orbit y) : y ∈ orbit x := by
  obtain ⟨⟨s,u⟩,_,rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨(s,if s then u else -u),Finset.mem_univ _,?_⟩
  ext i
  cases s <;> simp [edge]

theorem transversal (S : Finset (Bits b)) :
    ∃ T ⊆ S, S.card ≤ 2*b*T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, x ∈ orbit y → x = y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
    · subst S
      exact ⟨∅,by simp⟩
    have hn : x ∉ S \ orbit x := by simp [self_mem]
    have sub : S \ orbit x ⊂ S := ⟨Finset.sdiff_subset,fun f => hn (f hx)⟩
    obtain ⟨T,hT,hc,eq⟩ := ih _ sub
    have avoid : ∀ y ∈ T, y ∉ orbit x :=
      fun y hy => (Finset.mem_sdiff.mp (hT hy)).2
    refine ⟨insert x T,Finset.insert_subset hx (hT.trans sub.1),?_,?_⟩
    · have card : (S ∩ orbit x).card ≤ 2*b := by
        refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
        refine Finset.card_image_le.trans ?_
        simp [Turn, Fintype.card_prod,ZMod.card]
      rw [Finset.card_insert_of_notMem (fun h => hn (hT h)),Nat.mul_succ]
      have := Finset.card_sdiff_add_card_inter S (orbit x)
      omega
    · intro u hu v hv e
      rcases Finset.mem_insert.mp hu with rfl|hu₁ <;> rcases Finset.mem_insert.mp hv with rfl|hv
      · rfl
      · exact (avoid _ hv (symmetric e)).elim
      · exact (avoid _ hu₁ e).elim
      · exact eq _ hu₁ _ hv e

def bit (x : Bits b) (i : ZMod b) : ℕ := if i ∈ x then 1 else 0

def deg (x : Bits b) (i : ZMod b) := 4 + bit x (i-1) + bit x i

theorem aligned (x : Bits b) (t : Turn b) (i : ZMod b) :
    deg x (vertex t i) = deg (act x t) i := by
  rcases t with ⟨s,u⟩
  cases s
  · simp [deg,bit,vertex,edge,add_sub_assoc]
  · have e : u + 1 - i - 1 = u - i := by abel
    have d : u - (i - 1) = u + 1 - i := by abel
    simp [deg,bit,vertex,edge,e,d,add_right_comm]

omit [NeZero b] in
theorem odd_kernel (hb : Odd b) (f : ZMod b → ℤ)
    (hf : ∀ i, f (i-1) + f i = 0) (i : ZMod b) : f i = 0 := by
  have period (j : ZMod b) : f (j+1+1) = f j := by
    have h₁ := hf (j+1)
    have h₂ := hf (j+1+1)
    simp only [add_sub_cancel_right] at h₁ h₂
    omega
  have many (t : ℕ) : f (i+1+ ↑(2*t : ℕ)) = f (i+1) := by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.cast_add, Nat.cast_ofNat, show (2 : ZMod b) = 1+1 from one_add_one_eq_two.symm,
        ← add_assoc, ← add_assoc,period,ih]
  obtain ⟨k,hk⟩ := hb
  have e : i+1+ ↑(2*k : ℕ) = i := by
    rw [add_right_comm,add_assoc,←Nat.cast_succ, Nat.succ_eq_add_one, ← hk,ZMod.natCast_self,add_zero]
  have h := many k
  rw [e] at h
  have h' := hf (i+1)
  rw [add_sub_cancel_right] at h'
  omega

theorem match_iff (hb : Odd b) (x y : Bits b) (t : Turn b) :
    (∀ i, deg x i + deg yᶜ (vertex t i) - 2 = 8) ↔ x = act y t := by
  have compl (i : ZMod b) : bit (act yᶜ t) i + bit (act y t) i = 1 := by
    by_cases hi : edge t i ∈ y <;> simp [bit,hi]
  simp only [aligned]
  simp only [deg]
  constructor
  · intro h
    have zero := odd_kernel hb (fun j => (bit x j : ℤ) - bit (act y t) j) (by
      intro i
      have := h i
      have := compl i
      have := compl (i-1)
      omega)
    ext i
    have hi := zero i
    change (bit x i : ℤ) - bit (act y t) i = 0 at hi
    by_cases h₁ : i ∈ x <;> by_cases h₂ : i ∈ act y t <;>
      simp [bit,h₁,h₂] at hi ⊢
  · rintro rfl i
    have := compl i
    have := compl (i-1)
    omega


theorem many (b : ℕ) [NeZero b] :
    ∃ S : Finset (Bits b), b.choose (b/2) ≤ 2*b*S.card ∧
    (∀ x ∈ S, x.card = b/2) ∧ ∀ x ∈ S, ∀ y ∈ S, x ∈ orbit y → x = y := by
  obtain ⟨S,sub,hc,eq⟩ := transversal ((Finset.univ : Bits b).powersetCard (b/2))
  simp only [Finset.card_powersetCard,Finset.card_univ,ZMod.card] at hc
  exact ⟨S,hc,fun _ hx => (Finset.mem_powersetCard.mp (sub hx)).2,eq⟩

theorem lower {t m : ℕ} (ht : 10 ≤ t)
    (hc : (2*t+1).choose ((2*t+1)/2) ≤ 2*(2*t+1)*m) : 2^t ≤ m := by
  have poly : t*(2*(2*t+1)) ≤ 2^t := by
    clear hc
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]; nlinarith
  have h := Nat.four_pow_lt_mul_centralBinom t (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose,show 4 = 2^2 from rfl,←pow_mul,two_mul,pow_add,←two_mul] at h
  rw [show (2*t+1)/2=t by omega] at hc
  have g := (Nat.choose_le_choose t (show 2*t ≤ 2*t+1 by omega)).trans hc
  have a := Nat.mul_le_mul_left t g
  rw [←mul_assoc] at a
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left ((h.trans_le a).trans_le
    (Nat.mul_le_mul_right m poly)))

end Recognition.RevisionDisk.Cycle
