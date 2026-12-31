import HalfBound.ExactEnumerate

/-!
# Compact records for the finite verifier

The binary-to-code conversion is outside the proof obligation. A malformed
input cannot bypass enumeration or the checks on the resulting weighted
graphs. Only the decoded triple and steps are used by verifyAll.
-/

namespace HalfBound.StackCert

theorem exact_of_packed {p : ℕ} {txt : String}
    (hp : 8 ≤ p) (pass : verifyAll p (fromPacked p txt) = true) :
    PlanarDegreeSequences.Extremal.M p = (p-4)/2 :=
  exact_of_verifyAll hp pass

end HalfBound.StackCert

