import HalfBound.ExactStream
namespace HalfBound.StackCert
open PlanarDegreeSequences.Extremal
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def data26 := include_str "../.lake/finite-data/Order26.txt"
theorem exact_26 : M 26 = (26-4)/2 :=
  exact_of_stream (txt:=data26) (by decide) (by native_decide)
#print axioms HalfBound.StackCert.exact_26
end HalfBound.StackCert
