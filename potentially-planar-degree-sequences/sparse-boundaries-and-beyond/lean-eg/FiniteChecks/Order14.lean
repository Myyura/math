import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data14 := include_str "../.lake/finite-data/Order14.txt"
theorem exact_14 : M 14 = (14-4)/2 :=
  exact_of_stream (txt:=data14) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_14
end HalfBound.StackCert
