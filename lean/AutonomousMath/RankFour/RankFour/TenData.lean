import RankFour.Basic
import Mathlib.Tactic.FinCases

namespace RankFour.Ten

abbrev Slot := Fin 4
abbrev Index := Fin 13
abbrev Test := Fin 10

/-- Baselines, A, A, A⁻¹, B, B⁻¹, C, C⁻¹, D, D⁻¹. -/
def slot : Index → Slot := ![0, 1, 2, 3, 0, 1, 2, 1, 3, 1, 3, 0, 2]

/-- The first entry acts first. The last five rows test inverse pairs. -/
def wire : Test → Slot → Index :=
  ![![0, 1, 2, 3],
    ![4, 5, 12, 3],
    ![4, 9, 12, 10],
    ![11, 7, 12, 8],
    ![4, 7, 6, 8],
    ![4, 1, 6, 3],
    ![0, 5, 6, 3],
    ![0, 7, 2, 8],
    ![0, 9, 2, 10],
    ![11, 1, 12, 3]]

def neg (t : Test) (i : Slot) : Bool := t == 4 && i == 3

theorem correct (t : Test) (i : Slot) : slot (wire t i) = i := by
  fin_cases t <;> fin_cases i <;> rfl

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

def factor (v : Index → (Module.End K E)ˣ) (t : Test) (i : Slot) : (Module.End K E)ˣ :=
  if neg t i then -v (wire t i) else v (wire t i)

def product (v : Index → (Module.End K E)ˣ) (t : Test) : (Module.End K E)ˣ :=
  factor v t 3 * factor v t 2 * factor v t 1 * factor v t 0

end RankFour.Ten
