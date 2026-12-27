import R009Check5
namespace Hex.Five
set_option maxHeartbeats 4000000
theorem verified : allPass 15 16 && allPass 16 15 && allPass 16 16 := by native_decide
#print axioms verified
end Hex.Five
