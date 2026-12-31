import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data28 := include_str "../.lake/finite-data/Order28.txt"
theorem exact_28 : M 28 = (28-4)/2 :=
  exact_of_stream (txt:=data28) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_28
end HalfBound.StackCert
