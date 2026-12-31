import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data9 := include_str "../.lake/finite-data/Order9.txt"
theorem exact_9 : M 9 = (9-4)/2 :=
  exact_of_stream (txt:=data9) (by decide) (by decide +kernel)
#print axioms HalfBound.StackCert.exact_9
end HalfBound.StackCert
