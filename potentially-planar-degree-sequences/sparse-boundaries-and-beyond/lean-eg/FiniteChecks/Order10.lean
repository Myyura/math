import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data10 := include_str "../.lake/finite-data/Order10.txt"
theorem exact_10 : M 10 = (10-4)/2 :=
  exact_of_stream (txt:=data10) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_10
end HalfBound.StackCert
