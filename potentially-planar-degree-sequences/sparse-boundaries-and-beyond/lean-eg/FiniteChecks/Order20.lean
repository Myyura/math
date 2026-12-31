import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data20 := include_str "../.lake/finite-data/Order20.txt"
theorem exact_20 : M 20 = (20-4)/2 :=
  exact_of_stream (txt:=data20) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_20
end HalfBound.StackCert
