import HalfBound.LowIcosa
import BoundaryCorollaries
import SparseBoundary.GraphUnion

/-! The low-degree completion in Section 4.4, including the case of a
third-degree vertex temporarily lowered to two for the bridge. -/

namespace HalfBound
open SparseBoundary ErdosGallai

private theorem sum_high (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 5) :
    xs.sum ≤ 5 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.sum_cons, List.length_cons]; omega

private theorem tail_low (xs : List ℕ) (h : ∀ x ∈ xs, 2 ≤ x) (j : ℕ) :
    min 2 j * xs.length ≤ (xs.map (min j)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hi := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem graphic_two_to_five {d : List ℕ} (size : 8 ≤ d.length)
    (range : ∀ x ∈ d, 2 ≤ x ∧ x ≤ 5) (even : d.sum % 2 = 0) :
    Graphic d := by
  let le := fun x y : ℕ => decide (x ≥ y)
  let s := d.mergeSort le
  have perm : s.Perm d := List.mergeSort_perm ..
  have sorted : s.Pairwise (· ≥ ·) := by
    simpa [s,le] using List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) d
  apply (graphic_perm perm).mp
  apply graphic_of_eg sorted
  refine ⟨by rw [perm.sum_nat, even], ?_⟩
  intro j hj
  have h := sum_high (s.take j) fun x hx =>
    (range x (perm.mem_iff.mp (List.mem_of_mem_take hx))).2
  have l := tail_low (s.drop j) (fun x hx =>
    (range x (perm.mem_iff.mp (List.mem_of_mem_drop hx))).1) j
  rw [List.length_take, Nat.min_eq_left hj] at h
  rw [List.length_drop] at l
  have hs := perm.length_eq
  by_cases big : j ≥ 6
  · have hu := Nat.mul_le_mul_left j (show 5 ≤ j-1 by omega)
    omega
  · have sm : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases sm with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at * <;> omega

private theorem low_small (t a b c : ℕ) (ht : 8 ≤ t) (hc : c < 12)
    (even : (a+c)%2=0) :
    Planaric (List.replicate t 2 ++ List.replicate a 3 ++
              List.replicate b 4 ++ List.replicate c 5) := by
  let d := List.replicate t 2 ++ List.replicate a 3 ++
           List.replicate b 4 ++ List.replicate c 5
  have len : 8 ≤ d.length := by simp [d]; omega
  have r : ∀ x ∈ d, 2 ≤ x ∧ x ≤ 5 := by
    intro x hx
    simp only [d,List.mem_append,List.mem_replicate] at hx
    omega
  have gr := graphic_two_to_five len r (by simp [d]; omega)
  have size : d ≠ [] := List.length_pos_iff.mp (by omega)
  have pos : ∀ x ∈ d, 1 ≤ x := fun x hx => by have := r x hx; omega
  have bound : d.sum + 2 + 2 * d.count 1 ≤ 4 * d.length := by
    have zero : d.count 1 = 0 := List.count_eq_zero.mpr fun hv => by have := r 1 hv; omega
    rw [zero]; simp [d]; omega
  apply (first_boundary d size pos gr bound).mpr
  intro p
  have h : d.length = 6 := p.length_eq
  omega

/-- Every dozen fives can be handled separately. The final block needs
eight twos independently of its length and may contain additional twos. -/
theorem low' (t a b c : ℕ) (ht : 8 ≤ t) (even : (a+c)%2=0) :
    Planaric (List.replicate t 2 ++ List.replicate a 3 ++
              List.replicate b 4 ++ List.replicate c 5) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases small : c < 12
    · exact low_small t a b c ht small even
    · have h := planaric_append (ih (c-12) (by omega) (by omega)) icosa
      rw [List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel (by omega)] at h
      exact h

theorem low (a b c : ℕ) (even : (a+c)%2=0) :
    Planaric (List.replicate 8 2 ++ List.replicate a 3 ++
              List.replicate b 4 ++ List.replicate c 5) :=
  low' _ a b c le_rfl even

end HalfBound
