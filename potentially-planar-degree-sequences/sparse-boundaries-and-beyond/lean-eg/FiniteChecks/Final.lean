import HalfBound.ExactFinalMiddle
import FiniteChecks.Orders
import FiniteChecks.Groups
import FiniteChecks.Extra
import FiniteChecks.Screen

/-!
# The sharp extremal theorem for every order at least eight

This is the entry point for the computer-assisted result. The general
large-order theorem and its equality classification are in
HalfBound.ExactMaximum and do not use the finite computations.
-/
namespace HalfBound
open SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal StackCert
open PlanarDegreeSequences.Spectrum
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

/-- Every admissible order has the stated maximum, attained by the
sequence with three universal vertices. -/
theorem exact_maximum {p : ℕ} (hp : 8 ≤ p) :
    IsGreatest (budgets p) ((p-4)/2) ∧ M p = (p-4)/2 ∧ T (symmetric p) = M p := by
  by_cases big : 235 ≤ p
  · exact exact_maximum_large big
  obtain ⟨gr,lower,_⟩ := extremal hp
  have e : M p = (p-4)/2 := by
    by_cases small : p ≤ 31
    · exact exact_small hp small
    apply Nat.le_antisymm _ lower
    obtain ⟨h,len,lo,sum,hg,m⟩ := gr.1
    subst p
    rw [← T_of_minimum m]
    exact exact_middle screen_checked (groups_checked.append extra_checked) (by omega) lo sum hg
  exact ⟨e ▸ gr,e,(T_symmetric hp).trans e.symm⟩

/-- Existence in the same simple-graph model used throughout the paper. -/
theorem exact_graph {h : List ℕ} (hp : 8 ≤ h.length)
    (lo : ∀ x ∈ h, 3 ≤ x) (sum : h.sum+12=6*h.length) (hg : Graphic h) :
    Planaric (h ++ List.replicate ((h.length-4)/2) 2) := by
  apply (append_iff hp lo sum hg _).mpr
  rw [← (exact_maximum hp).2.1]
  exact (stable hp lo sum hg).1

/-- A second, inequivalent maximizer at each odd order in the range. -/
theorem exact_odd_tie {p : ℕ} (hp : 8 ≤ p) (odd : p%2=1) :
    ¬ (oddSecond p).Perm (symmetric p) ∧ T (oddSecond p) = M p :=
  ⟨oddSecond_distinct hp, (T_oddSecond hp odd).trans (exact_maximum hp).2.1.symm⟩

#print axioms HalfBound.exact_maximum
#print axioms HalfBound.exact_graph
#print axioms HalfBound.exact_odd_tie
#print axioms HalfBound.exact_maximum_large
#print axioms HalfBound.exact_equality_large
end HalfBound
