import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data27 := include_str "../.lake/finite-data/Order27.txt"
theorem exact_27 : M 27 = (27-4)/2 :=
  exact_of_stream (txt:=data27) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_27
end HalfBound.StackCert
