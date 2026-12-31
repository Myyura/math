import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data12 := include_str "../.lake/finite-data/Order12.txt"
theorem exact_12 : M 12 = (12-4)/2 :=
  exact_of_stream (txt:=data12) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_12
end HalfBound.StackCert
