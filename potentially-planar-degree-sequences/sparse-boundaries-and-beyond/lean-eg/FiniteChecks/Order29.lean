import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data29 := include_str "../.lake/finite-data/Order29.txt"
theorem exact_29 : M 29 = (29-4)/2 :=
  exact_of_stream (txt:=data29) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_29
end HalfBound.StackCert
