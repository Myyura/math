import HalfBound.ExactMaximum
open HalfBound SparseBoundary PlanarDegreeSequences PlanarDegreeSequences.Extremal

example {p : ℕ} (hp : 235 ≤ p) :
    IsGreatest (budgets p) ((p-4)/2) ∧ M p = (p-4)/2 ∧ T (Spectrum.symmetric p) = M p :=
  exact_maximum_large hp
example {h : List ℕ} (hp : 235 ≤ h.length)
    (lo : ∀ d ∈ h, 3 ≤ d) (sum : h.sum + 12 = 6*h.length) (hg : Graphic h) :
    T h = M h.length ↔ h.Perm (Spectrum.symmetric h.length) ∨
      (h.length % 2 = 1 ∧ h.Perm (oddSecond h.length)) :=
  exact_equality_large hp lo sum hg

#print axioms HalfBound.exact_allocate_general
#print axioms HalfBound.exact_small_allocate_general
#print axioms HalfBound.exact_peak_strong
#print axioms HalfBound.strip_pack
#print axioms HalfBound.exactPatch
#print axioms HalfBound.FlexPack.realize
#print axioms HalfBound.SevenPack.realize
#print axioms HalfBound.T_symmetric
#print axioms HalfBound.oddSecond_distinct
#print axioms HalfBound.oddSecond_witness
#print axioms HalfBound.exact_narrow
#print axioms HalfBound.exact_rigidity
#print axioms HalfBound.exact_graph_large
#print axioms HalfBound.exact_maximum_large
#print axioms HalfBound.exact_equality_large
