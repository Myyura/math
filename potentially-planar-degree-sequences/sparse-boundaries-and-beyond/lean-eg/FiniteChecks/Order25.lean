import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data25 := include_str "../.lake/finite-data/Order25.txt"
theorem exact_25 : M 25 = (25-4)/2 :=
  exact_of_stream (txt:=data25) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_25
end HalfBound.StackCert
