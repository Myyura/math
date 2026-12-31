import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data13 := include_str "../.lake/finite-data/Order13.txt"
theorem exact_13 : M 13 = (13-4)/2 :=
  exact_of_stream (txt:=data13) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_13
end HalfBound.StackCert
