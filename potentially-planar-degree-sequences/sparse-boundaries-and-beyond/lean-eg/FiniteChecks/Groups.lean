import HalfBound.ExactFamilyKeys
import HalfBound.ExactGroups
namespace HalfBound.StackCert
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def groupData := include_str "../.lake/finite-data/Groups.txt"

theorem groups_checked : GroupsCovered familyKeys :=
  groups_of_verify (txt:=groupData) (by native_decide)
#print axioms HalfBound.StackCert.groups_checked
end HalfBound.StackCert

