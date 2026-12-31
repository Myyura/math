import RevisionBatch
import PartitionInput

/-! Item positions and occurrence labels in the construction of §3.1.
The order places the original occurrences into triples.  It need not make
the triples have equal weight until we ask for the prescribed root degrees. -/
namespace Recognition.RevisionConstruction
open Reduction RevisionBase SATBridge

abbrev Place (I : Instance) := Fin I.bins × Fin 3

structure Plan (I : Instance) where
  valid : Valid I
  order : Place I ≃ Fin I.weights.length

namespace Plan
variable {I : Instance} (P : Plan I)
def weight (i : Place I) := I.weights[(P.order i).val]
def total (r : Fin I.bins) := ∑ j : Fin 3, P.weight (r,j)
def balanced := ∀ r, P.total r = I.capacity

theorem arbitrary (h : Valid I) : Nonempty (Plan I) := by
  exact ⟨h,Fintype.equivFinOfCardEq (by simp [Place,h.2.1,Nat.mul_comm])⟩

theorem of_partition (h : Valid I) (p : ThreePartition I) : ∃ P : Plan I, P.balanced := by
  classical
  obtain ⟨f, hf⟩ := (indexed_assignment I).mp p
  let e (r : Fin I.bins) : Fin 3 ≃ ↥(fiber f r) :=
    (Fintype.equivFinOfCardEq (by simp [(hf r).1])).symm
  let g (i : Place I) := (e i.1 i.2).val
  have eq (i : Place I) : f (g i) = i.1 := (Finset.mem_filter.mp (e i.1 i.2).property).2
  have gi : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hg
    have : a = c := (eq _).symm.trans ((congrArg f hg).trans (eq _))
    subst c
    have : b = d := (e a).injective (Subtype.ext hg)
    rw [this]
  let o := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨gi, by simp [Place,h.2.1,Nat.mul_comm]⟩)
  refine ⟨⟨h,o⟩,fun r => ?_⟩
  let w (i : Fin I.weights.length) := I.weights[i.val]
  change (∑ j, w (e r j).val) = I.capacity
  exact ((e r).sum_comp (fun i => w i.val)).trans
    ((Finset.sum_coe_sort (fiber f r) w).trans (hf r).2)

abbrev UnitPos := Σ i : Place I, Fin (P.weight i)

noncomputable def number : P.UnitPos ≃ Fin (mass I) :=
  Fintype.equivFinOfCardEq (by
    simp only [UnitPos,Fintype.card_sigma,Fintype.card_fin]
    rw [show (∑ i, P.weight i) = ∑ j : Fin I.weights.length, I.weights[j.val] from
      P.order.sum_comp (fun j => I.weights[j.val]), ← List.sum_ofFn, List.ofFn_getElem]
    exact P.valid.2.2.1)

def a (i : Place I) := startA I + (P.order i).val
def item (i : Place I) := startI I + (P.order i).val
def root (r : Fin I.bins) := startR I + r.val
def cap (i : Place I) := startY I + i.2.val * I.bins + i.1.val

def offset (I : Instance) (t : Fin 4) : Nat :=
  if t = 0 then startX0 I else if t = 1 then startX1 I else if t = 2 then startX2 I else startX3 I

noncomputable def x (t : Fin 4) (u : P.UnitPos) := offset I t + (P.number u).val

theorem a_inj : Function.Injective P.a := fun _ _ e => P.order.injective (Fin.ext (Nat.add_left_cancel e))
theorem item_inj : Function.Injective P.item := fun _ _ e => P.order.injective (Fin.ext (Nat.add_left_cancel e))
theorem root_inj : Function.Injective (root (I := I)) := fun _ _ e => Fin.ext (Nat.add_left_cancel e)
theorem cap_inj : Function.Injective (cap (I := I)) := by
  rintro ⟨r,t⟩ ⟨s,u⟩ h
  fin_cases t <;> fin_cases u <;> simp [cap] at h ⊢ <;> omega

theorem x_inj {t u : Fin 4} {i j : P.UnitPos} (e : P.x t i = P.x u j) :
    t = u ∧ i = j := by
  have : t = u := by
    have a := (P.number i).isLt
    have b := (P.number j).isLt
    fin_cases t <;> fin_cases u <;>
      simp [x,offset,startX3,startX2,startY,startX1] at e ⊢ <;> omega
  subst u
  exact ⟨rfl,P.number.injective (Fin.ext (Nat.add_left_cancel e))⟩

theorem a_bounds (i) : startA I ≤ P.a i ∧ P.a i < startX0 I := by
  have := (P.order i).isLt
  have := P.valid.2.1
  unfold a startX0; omega

theorem item_bounds (i) : startI I ≤ P.item i ∧ P.item i < startR I := by
  have := (P.order i).isLt
  have := P.valid.2.1
  unfold item startR; omega

theorem root_bounds (r : Fin I.bins) : startR I ≤ root r ∧ root r < s I := by
  unfold root s startR startI startX3 startX2 startY startX1 startX0 startA
  omega

theorem cap_bounds (i : Place I) : startY I ≤ cap i ∧ cap i < startX2 I := by
  rcases i with ⟨r,t⟩
  fin_cases t <;> simp [cap,startX2] <;> omega

theorem x_bounds (t : Fin 4) (u : P.UnitPos) :
    (startX0 I ≤ P.x t u ∧ P.x t u < startY I) ∨
    (startX2 I ≤ P.x t u ∧ P.x t u < startI I) := by
  have := (P.number u).isLt
  fin_cases t <;> simp [x,offset,startI,startX3,startX2,startY,startX1] <;> omega

theorem cover {α : Type} {n : Nat} (e : α ≃ Fin n) (b v : Nat) :
    (∃ i, b + (e i).val = v) ↔ b ≤ v ∧ v < b+n := by
  constructor
  · rintro ⟨i,rfl⟩; omega
  · intro h
    refine ⟨e.symm ⟨v-b,by omega⟩,?_⟩
    rw [e.apply_symm_apply]
    simp; omega

theorem a_range (v : Nat) : (∃ i, P.a i = v) ↔ startA I ≤ v ∧ v < startX0 I := by
  unfold a startX0
  rw [cover,P.valid.2.1]

theorem item_range (v : Nat) :
    (∃ i, P.item i = v) ↔ startI I ≤ v ∧ v < startR I := by
  unfold item startR
  rw [cover,P.valid.2.1]

theorem root_range (I : Instance) (v : Nat) :
    (∃ r : Fin I.bins, root r = v) ↔ startR I ≤ v ∧ v < s I := by
  have e : s I = startR I + I.bins := by
    unfold s startR startI startX3 startX2 startY startX1 startX0 startA; omega
  rw [e]
  exact cover (Equiv.refl _) _ _

theorem cap_range (I : Instance) (v : Nat) :
    (∃ i : Place I, cap i = v) ↔ startY I ≤ v ∧ v < startX2 I := by
  constructor
  · rintro ⟨i,rfl⟩; exact cap_bounds i
  intro h
  unfold startX2 at h
  by_cases h₁ : v < startY I + I.bins
  · exact ⟨(⟨v-startY I,by omega⟩,0),by simp [cap]; omega⟩
  by_cases h₂ : v < startY I + 2*I.bins
  · exact ⟨(⟨v-(startY I+I.bins),by omega⟩,1),by simp [cap]; omega⟩
  · exact ⟨(⟨v-(startY I+2*I.bins),by omega⟩,2),by simp [cap]; omega⟩

theorem x_range (t : Fin 4) (v : Nat) :
    (∃ i, P.x t i = v) ↔ offset I t ≤ v ∧ v < offset I t + mass I := cover P.number _ _

theorem positions :
    startA I ≤ startX0 I ∧ startX0 I ≤ startY I ∧ startY I ≤ startX2 I ∧
    startX2 I ≤ startI I ∧ startI I ≤ startR I ∧ startR I ≤ s I := by
  unfold s startR startI startX3 startX2 startY startX1 startX0 startA; omega

end Plan
end Recognition.RevisionConstruction
