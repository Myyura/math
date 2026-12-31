import PlanarDegreeSequences.Extremal

/-!
The lower bound in Theorem 1.4 and the symmetric family of Section 4.1.
The proof is linked to the original graph predicate.  The three-pole
obstruction uses a forbidden K₃,₃ minor.  Both parities have explicit
matching constructions in PlanarDegreeSequences.SpectrumConstruct.
-/

namespace PlanarDegreeSequences.Extremal
open SparseBoundary Spectrum

/-- The symmetric witness is an admissible input of the stipulated order.
The last conjunct characterizes *every* possible number of appended twos
using the actual simple-graph realization predicate. -/
theorem symmetric_witness {p : ℕ} (hp : 8 ≤ p) :
    let h := symmetric p
    h.length = p ∧ (∀ x ∈ h, 3 ≤ x) ∧ h.sum + 12 = 6 * p ∧
    Graphic h ∧ Budget.IsMinimum h 0 ((p-4)/2) ∧
    ∀ t : ℕ, Planaric (h ++ List.replicate t 2) ↔ (p-4)/2 ≤ t := by
  obtain ⟨g, m⟩ := symmetric_minimum p hp
  refine ⟨?_, ?_, ?_, g, m, ?_⟩
  · simp [symmetric]; omega
  · intro x hx
    simp only [symmetric, List.mem_cons, List.mem_replicate] at hx
    omega
  · simp [symmetric]; omega
  · intro t
    have pos : ∃ x ∈ symmetric p, 0 < x :=
      ⟨p-1, by simp [symmetric], by omega⟩
    have eq : Budget.Feasible (symmetric p) 0 t ↔
        Planaric (symmetric p ++ List.replicate t 2) := by
      simpa only [Budget.Feasible, List.replicate_zero, List.append_nil] using
        (planaric_perm (List.perm_append_comm (l₁ := List.replicate t 2) (l₂ := symmetric p)))
    exact eq.symm.trans (Budget.minimum_iff pos m t)

/-- The lower bound is attained as a minimum, and the maximum is attained
as well.  This does not assert that these two values coincide. -/
theorem symmetric_lower_bound {p : ℕ} (hp : 8 ≤ p) :
    (p-4)/2 ∈ budgets p ∧ IsGreatest (budgets p) (M p) ∧ (p-4)/2 ≤ M p := by
  obtain ⟨len, min, total, g, m, _⟩ := symmetric_witness hp
  have low : (p-4)/2 ∈ budgets p := ⟨symmetric p, len, min, total, g, m⟩
  have greatest := (maximum_and_bounds hp).1
  exact ⟨low, greatest, greatest.2 low⟩

/-- The complete minimum expression in Theorem 1.4 for orders where the
earlier bound already implies the half-order estimate. -/
theorem bounds_through_92 {p : ℕ} (hp : 8 ≤ p) (small : p ≤ 92) :
    (p-4)/2 ≤ M p ∧ M p ≤ min (p-6) (p/2+40) := by
  have h := (maximum_and_bounds hp).2
  omega

end PlanarDegreeSequences.Extremal
