import FiniteChecks.Order8
import FiniteChecks.Order9
import FiniteChecks.Order10
import FiniteChecks.Order11
import FiniteChecks.Order12
import FiniteChecks.Order13
import FiniteChecks.Order14
import FiniteChecks.Order15
import FiniteChecks.Order16
import FiniteChecks.Order17
import FiniteChecks.Order18
import FiniteChecks.Order19
import FiniteChecks.Order20
import FiniteChecks.Order21
import FiniteChecks.Order22
import FiniteChecks.Order23
import FiniteChecks.Order24
import FiniteChecks.Order25
import FiniteChecks.Order26
import FiniteChecks.Order27
import FiniteChecks.Order28
import FiniteChecks.Order29
import FiniteChecks.Order30
import FiniteChecks.Order31
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxHeartbeats 0

theorem exact_small {p : ℕ} (hp : 8 ≤ p) (hp' : p ≤ 31) : M p = (p-4)/2 := by
  by_cases h8 : p = 8
  · subst p; exact exact_8
  by_cases h9 : p = 9
  · subst p; exact exact_9
  by_cases h10 : p = 10
  · subst p; exact exact_10
  by_cases h11 : p = 11
  · subst p; exact exact_11
  by_cases h12 : p = 12
  · subst p; exact exact_12
  by_cases h13 : p = 13
  · subst p; exact exact_13
  by_cases h14 : p = 14
  · subst p; exact exact_14
  by_cases h15 : p = 15
  · subst p; exact exact_15
  by_cases h16 : p = 16
  · subst p; exact exact_16
  by_cases h17 : p = 17
  · subst p; exact exact_17
  by_cases h18 : p = 18
  · subst p; exact exact_18
  by_cases h19 : p = 19
  · subst p; exact exact_19
  by_cases h20 : p = 20
  · subst p; exact exact_20
  by_cases h21 : p = 21
  · subst p; exact exact_21
  by_cases h22 : p = 22
  · subst p; exact exact_22
  by_cases h23 : p = 23
  · subst p; exact exact_23
  by_cases h24 : p = 24
  · subst p; exact exact_24
  by_cases h25 : p = 25
  · subst p; exact exact_25
  by_cases h26 : p = 26
  · subst p; exact exact_26
  by_cases h27 : p = 27
  · subst p; exact exact_27
  by_cases h28 : p = 28
  · subst p; exact exact_28
  by_cases h29 : p = 29
  · subst p; exact exact_29
  by_cases h30 : p = 30
  · subst p; exact exact_30
  by_cases h31 : p = 31
  · subst p; exact exact_31
  omega
#print axioms HalfBound.StackCert.exact_small
end HalfBound.StackCert

