import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data15 := include_str "../.lake/finite-data/Order15.txt"
theorem exact_15 : M 15 = (15-4)/2 :=
  exact_of_stream (txt:=data15) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_15
end HalfBound.StackCert
