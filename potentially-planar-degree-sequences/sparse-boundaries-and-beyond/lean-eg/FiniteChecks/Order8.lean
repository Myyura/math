import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data8 := include_str "../.lake/finite-data/Order8.txt"
theorem exact_8 : M 8 = (8-4)/2 :=
  exact_of_stream (txt:=data8) (by decide) (by decide +kernel)
#print axioms HalfBound.StackCert.exact_8
end HalfBound.StackCert
