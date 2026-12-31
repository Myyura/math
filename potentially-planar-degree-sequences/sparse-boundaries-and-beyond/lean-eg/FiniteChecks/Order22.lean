import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data22 := include_str "../.lake/finite-data/Order22.txt"
theorem exact_22 : M 22 = (22-4)/2 :=
  exact_of_stream (txt:=data22) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_22
end HalfBound.StackCert
