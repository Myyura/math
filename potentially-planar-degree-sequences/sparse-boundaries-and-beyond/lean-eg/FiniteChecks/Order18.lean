import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data18 := include_str "../.lake/finite-data/Order18.txt"
theorem exact_18 : M 18 = (18-4)/2 :=
  exact_of_stream (txt:=data18) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_18
end HalfBound.StackCert
