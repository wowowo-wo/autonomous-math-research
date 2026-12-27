import R013Packed
namespace Windows
theorem window (i : Nat) (hi : i < 33554432) : localOK i = true := by
  have check : allOK 33554432 = true := by native_decide
  exact extract check i hi
#print axioms window
end Windows
