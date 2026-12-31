import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data21 := include_str "../.lake/finite-data/Order21.txt"
theorem exact_21 : M 21 = (21-4)/2 :=
  exact_of_stream (txt:=data21) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_21
end HalfBound.StackCert
