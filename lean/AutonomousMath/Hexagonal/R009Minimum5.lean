import R009Enum5
import R009Pass5
namespace Hex.Five

theorem separating : Twelve := certified verified

theorem lower {w k : Nat} (h : Attain 5 w k) : (w+5)/6 ≤ k :=
  reduction (recover separating) h

theorem mean {w k : Nat} (h : Attain 5 w k) : 5*w ≤ 30*k := by
  have := lower h
  omega

theorem minimum (w : Nat) (n : 7 ≤ w) :
    Attain 5 w ((w+5)/6) ∧ ∀ k, Attain 5 w k → (w+5)/6 ≤ k :=
  widthFive separating w n

#print axioms separating
#print axioms mean
#print axioms minimum
end Hex.Five
