import HalfBound.ExactFamilyKeysExtra
import HalfBound.ExactGroups
namespace HalfBound.StackCert
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def extraData := include_str "../.lake/finite-data/Extra.txt"

theorem extra_checked : GroupsCovered familyKeysExtra :=
  groups_of_verify (txt:=extraData) (by native_decide)
#print axioms HalfBound.StackCert.extra_checked
end HalfBound.StackCert

