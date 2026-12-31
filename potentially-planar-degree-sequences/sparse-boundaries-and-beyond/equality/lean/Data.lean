import StrictRuntime
import Screen
import Seeds
namespace HalfBound.Strict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def lowData := include_str "low.txt"
def highData := include_str "high.txt"
theorem low_checked : checkLow seeds lowData = true := by native_decide
theorem high_checked : checkHigh keys highData = true := by native_decide
#print axioms low_checked
#print axioms high_checked
end HalfBound.Strict
