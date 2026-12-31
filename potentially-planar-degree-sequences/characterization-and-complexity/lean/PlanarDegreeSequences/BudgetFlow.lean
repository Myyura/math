import PlanarDegreeSequences.FixedBudget

/-! The orders in the construction preceding the cut argument in Theorem 5.2. -/
namespace PlanarDegreeSequences.FixedBudget

/-- The third face round supplies its usual cubic vertices. The extra two
cubic vertices for each pair enter the core, while the twos enter only
the augmented list. These identities use just the size of the source. -/
theorem budget_flow (d : List Nat) (r : Nat) (size : 4 ≤ d.length) :
    let n := d.length
    let a := full d
    let b := full a
    let c := full b
    let h := core d r
    let p := h.length
    a.length = 3*n - 4 ∧
    b.length = 9*n - 16 ∧
    c.length = 27*n - 52 ∧
    p = c.length + 2*r ∧
    p = 27*n - 52 + 2*r ∧
    (h ++ List.replicate r 2).length = p + r ∧
    (r = n - 3 → p = 29*(r+1) ∧ p/29 - 1 = r) := by
  have applied : (core d r).length = (full (full (full d))).length + 2*r := by
    simp only [core, oldRow, List.length_append, List.length_map,
      List.length_range, List.length_replicate, full_length]
    omega
  have first : (full d).length = 3*d.length - 4 := by rw [full_length]; omega
  have second : (full (full d)).length = 9*d.length - 16 := by
    rw [full_length, first]
    omega
  have third : (full (full (full d))).length = 27*d.length - 52 := by
    rw [full_length, second]
    omega
  have count := applied.trans (congrArg (· + 2*r) third)
  refine ⟨first, second, third, applied, count, by simp, ?_⟩
  intro linear
  have p : (core d r).length = 29*(r+1) := by rw [count]; omega
  exact ⟨p, by rw [p]; omega⟩

end PlanarDegreeSequences.FixedBudget
