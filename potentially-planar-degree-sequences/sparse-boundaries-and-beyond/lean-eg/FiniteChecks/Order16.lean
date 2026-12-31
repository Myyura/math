import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data16 := include_str "../.lake/finite-data/Order16.txt"
theorem exact_16 : M 16 = (16-4)/2 :=
  exact_of_stream (txt:=data16) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_16
end HalfBound.StackCert
