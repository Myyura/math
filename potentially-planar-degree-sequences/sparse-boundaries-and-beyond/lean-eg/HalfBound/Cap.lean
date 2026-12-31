import BoundaryEG
import SparseBoundary.InteriorRepairs

/-! The Erdős–Gallai estimate at degree sum 6n-12.
The input need not be sorted. -/

namespace HalfBound
open SparseBoundary

private theorem sum_le_cap (d : List Nat) (cap : Nat) (hi : ∀ x ∈ d, x ≤ cap) :
    d.sum ≤ d.length * cap := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have := ih (fun y hy => hi y (by simp [hy]))
    have := hi x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

private theorem tail_need (d : List Nat) (k : Nat) (lo : ∀ x ∈ d, 3 ≤ x) :
    3 * d.length ≤ d.sum ∧ min 3 k * d.length ≤ (d.map (min k)).sum := by
  induction d with
  | nil => simp
  | cons x d ih =>
    obtain ⟨left,right⟩ := ih (fun y hy => lo y (by simp [hy]))
    have := lo x (by simp)
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    omega

/-- The large cuts have margin at least (k-3)(k-4). -/
theorem dense_margin {d : List Nat} (lo : ∀ x ∈ d, 3 ≤ x)
    (sum : d.sum + 12 = 6*d.length) {k : Nat} (three : 3 ≤ k) (len : k ≤ d.length) :
    (d.take k).sum + (k-3)*(k-4) ≤ k*(k-1) + ((d.drop k).map (min k)).sum := by
  have ⟨floor,cost⟩ := tail_need (d.drop k) k (fun x hx => lo x (List.mem_of_mem_drop hx))
  rw [List.length_drop] at floor cost
  rw [Nat.min_eq_left three] at cost
  have split : (d.take k).sum + (d.drop k).sum = d.sum := by
    rw [← List.sum_append,List.take_append_drop]
  have square : k*(k-1) + 12 = (k-3)*(k-4) + 6*k := by
    by_cases four : k = 3
    · subst k; decide
    obtain ⟨j,rfl⟩ : ∃ j, k=j+4 := ⟨k-4,by omega⟩
    rw [show j+4-1=j+3 by omega,show j+4-3=j+1 by omega,show j+4-4=j by omega]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega
  omega

/-- Among lists of minimum degree at least three and sum 6n-12, the
individual degree cap exactly characterizes graphicality. -/
theorem graphic_iff_cap {h : List Nat} (lo : ∀ x ∈ h, 3 ≤ x)
    (sum : h.sum + 12 = 6*h.length) : Graphic h ↔ ∀ x ∈ h, x < h.length := by
  refine ⟨fun gr => graphic_degree_lt gr, ?_⟩
  intro hi
  let le := fun x y : Nat => decide (x ≥ y)
  let d := h.mergeSort le
  have perm : d.Perm h := List.mergeSort_perm ..
  have sorted : d.Pairwise (· ≥ ·) := by
    simpa [d,le] using List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) h
  have L (x) (hx : x ∈ d) := lo x (perm.mem_iff.mp hx)
  have V : d.sum + 12 = 6*d.length := by rw [perm.sum_nat,perm.length_eq,sum]
  apply (graphic_perm perm).mp
  apply ErdosGallai.graphic_of_eg sorted
  refine ⟨by omega, ?_⟩
  intro k len
  by_cases big : 3 ≤ k
  · have := dense_margin L V big len
    omega
  have cap := sum_le_cap (d.take k) (d.length-1) (fun x hx => by
    have := hi x (perm.mem_iff.mp (List.mem_of_mem_take hx))
    rw [perm.length_eq]; omega)
  rw [List.length_take, Nat.min_eq_left len] at cap
  have tail := (tail_need (d.drop k) k (fun x hx => L x (List.mem_of_mem_drop hx))).2
  rw [List.length_drop, Nat.min_eq_right (by omega : k ≤ 3)] at tail
  have small : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases small with rfl|rfl|rfl <;> omega

end HalfBound
