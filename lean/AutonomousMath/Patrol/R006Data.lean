import R006Read
namespace Rect

def gridHeader : Header := ((Read.header (include_str "headers.txt").toUTF8).run 0).1
def gridChecks := (include_str "checks.txt").toUTF8

set_option maxHeartbeats 0 in
theorem gridChecked : gridHeader.all gridChecks = true := by native_decide

end Rect
