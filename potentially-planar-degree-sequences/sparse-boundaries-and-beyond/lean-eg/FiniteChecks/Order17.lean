import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data17 := include_str "../.lake/finite-data/Order17.txt"
theorem exact_17 : M 17 = (17-4)/2 :=
  exact_of_stream (txt:=data17) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_17
end HalfBound.StackCert
