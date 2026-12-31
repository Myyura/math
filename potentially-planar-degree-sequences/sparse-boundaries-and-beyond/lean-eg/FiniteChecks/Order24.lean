import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data24 := include_str "../.lake/finite-data/Order24.txt"
theorem exact_24 : M 24 = (24-4)/2 :=
  exact_of_stream (txt:=data24) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_24
end HalfBound.StackCert
