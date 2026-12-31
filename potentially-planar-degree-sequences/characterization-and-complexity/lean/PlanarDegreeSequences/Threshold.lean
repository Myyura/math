import PlanarDegreeSequences.FixedComplexity

/-! Theorem 5.2 uses an upper bound on the number of twos. On the
promised domain, a certificate for exactly that number is equivalent. -/
namespace PlanarDegreeSequences.FixedComplexity
open Recognition SparseBoundary FixedVerifier Budget

theorem budget_certificate (q : Rule) (s : List Bool) (d : List Nat)
    (read : Wire.fields s = some d) (pos : ∃ x ∈ d, 0 < x) :
    (∃ t ≤ q.budget d.length, Feasible d 0 t) ↔
      ∃ w : List Bool, w.length ≤ 5*(2*s.length+q.constant+1)^3 ∧
        (FixedVerifier.run .unary q s w).value = true := by
  rw [←FixedVerifier.certificate]
  change _ ↔ Language _ _
  simp only [Language,read,Option.some.injEq,exists_eq_left']
  exact ⟨fun ⟨_,h,a⟩ => monotone pos a h,fun a => ⟨_,le_rfl,a⟩⟩

/-- On the linear reduction image the input core has order exactly
29(r+1), including outputs on negative and malformed inputs. -/
theorem divisible (s : List Bool) : 29 ∣ (outputCore .linear s).length :=
  ⟨pairs .linear s+1,linear_order s⟩

end PlanarDegreeSequences.FixedComplexity
