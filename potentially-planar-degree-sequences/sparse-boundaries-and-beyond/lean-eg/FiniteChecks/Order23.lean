import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data23 := include_str "../.lake/finite-data/Order23.txt"
theorem exact_23 : M 23 = (23-4)/2 :=
  exact_of_stream (txt:=data23) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_23
end HalfBound.StackCert
