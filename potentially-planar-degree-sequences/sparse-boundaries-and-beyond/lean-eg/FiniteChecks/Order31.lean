import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data31 := include_str "../.lake/finite-data/Order31.txt"
theorem exact_31 : M 31 = (31-4)/2 :=
  exact_of_stream (txt:=data31) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_31
end HalfBound.StackCert
