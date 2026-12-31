import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data19 := include_str "../.lake/finite-data/Order19.txt"
theorem exact_19 : M 19 = (19-4)/2 :=
  exact_of_stream (txt:=data19) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_19
end HalfBound.StackCert
