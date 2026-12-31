import HalfBound.ExactScreenRuntime
import HalfBound.ExactFamilyKeys
import HalfBound.ExactFamilyKeysExtra
namespace HalfBound
open StackCert
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem screen_checked : Screened (familyKeys ++ familyKeysExtra) := by
  unfold Screened
  native_decide

#print axioms HalfBound.screen_checked
end HalfBound

