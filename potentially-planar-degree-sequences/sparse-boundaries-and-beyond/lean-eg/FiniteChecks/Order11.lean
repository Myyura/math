import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data11 := include_str "../.lake/finite-data/Order11.txt"
theorem exact_11 : M 11 = (11-4)/2 :=
  exact_of_stream (txt:=data11) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_11
end HalfBound.StackCert
