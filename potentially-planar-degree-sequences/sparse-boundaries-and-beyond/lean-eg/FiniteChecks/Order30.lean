import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data30 := include_str "../.lake/finite-data/Order30.txt"
theorem exact_30 : M 30 = (30-4)/2 :=
  exact_of_stream (txt:=data30) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_30
end HalfBound.StackCert
