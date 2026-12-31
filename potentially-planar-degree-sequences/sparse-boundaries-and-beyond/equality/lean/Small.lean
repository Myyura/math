import StrictRuntime
import HalfBound.ExactWitness

namespace HalfBound.Strict
open PlanarDegreeSequences.Spectrum

/-- The four listed exceptions at orders eight and nine are precisely
the two regular families at those orders and the isolated nine-term list. -/
theorem named_forms {h : List ℕ} (m : ∃ d ∈ named, h.Perm d) :
    h.Perm (symmetric h.length) ∨
    (h.length%2=1 ∧ h.Perm (oddSecond h.length)) ∨
    (h.length=9 ∧ h.Perm [6,6,6,6,6,3,3,3,3]) := by
  obtain ⟨d,hd,perm⟩ := m
  rw [perm.length_eq]
  simp only [named,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact .inl perm
  · exact .inl perm
  · exact .inr (.inl ⟨rfl,perm⟩)
  · exact .inr (.inr ⟨rfl,perm⟩)

#print axioms named_forms
end HalfBound.Strict
