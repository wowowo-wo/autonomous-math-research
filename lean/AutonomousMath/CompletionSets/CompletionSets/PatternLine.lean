import CompletionSets.PatternLineForce

/-! # Necessity of the pattern criterion on arbitrary sets -/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical
open Finset

variable {X : Type*}

/-- The one-observation inequality is the same line argument with
one step. All longer tagged paths use a closing transfer pair. -/
theorem necessary {P : Spec X} (h : Works P) : Criterion P where
  edge x y ne obs := by
    let v (i : ℕ) := if i = 0 then x else y
    have free : chordless P 1 v := by
      constructor
      · intro i j lt hj
        have e : i = 0 := by omega
        have f : j = 1 := by omega
        simp [e,f,v,ne]
      intro i j lt hj
      omega
    have ok (i : ℕ) (hi : i < 1) : legal P (v i) (v (i+1)) false := by
      have e : i = 0 := by omega
      simpa [e,v,legal] using obs
    simpa [gain,v] using Line.path_bound (t := fun _ => false) h le_rfl free ok
  path _ _ _ hn free ok := Line.path_bound h (by omega) free ok

end
end CompletionSets.Pattern
