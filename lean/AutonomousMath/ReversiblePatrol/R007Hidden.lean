import Std

namespace Hidden
variable {V : Type}
def flip (p : V × V) : V × V := (p.2,p.1)
abbrev Word (V : Type) := List (V × V)
def back (w : Word V) := w.reverse.map flip

@[simp] theorem back_cat (a b : Word V) :
    back (a ++ b) = back b ++ back a := by simp [back]

@[simp] theorem back_back (a : Word V) : back (back a) = a := by
  induction a with
  | nil => rfl
  | cons x l ih =>
    rw [show x :: l = [x] ++ l from rfl, back_cat, back_cat, ih]
    rfl

def roundTrip (w : Word V) := w ++ back w
@[simp] theorem symmetric (w : Word V) : back (roundTrip w) = roundTrip w := by
  simp [roundTrip]

-- Supply the walks in reverse order of their numbering in PROOF.md.
def program : List (Word V) → Word V
  | [] => []
  | w :: ws => roundTrip (program ws ++ roundTrip w)

theorem shape (ws : List (Word V)) :
    ∃ a, program ws = a ++ back a := by
  cases ws with
  | nil => exact ⟨[],rfl⟩
  | cons w ws => exact ⟨program ws ++ roundTrip w,rfl⟩

theorem unfoldProgram (w : Word V) (ws : List (Word V)) :
    program (w :: ws) =
      program ws ++ roundTrip w ++ roundTrip w ++ program ws := by
  have h : back (program ws) = program ws := by
    obtain ⟨a,ha⟩ := shape ws
    simp [ha]
  rw [program, roundTrip, back_cat, symmetric, h]
  simp only [List.append_assoc]

theorem suffix (ws : List (Word V)) (w : Word V) (hw : w ∈ ws) :
    ∃ p a, program ws = p ++ roundTrip w ++ a ++ back a := by
  induction ws with
  | nil => simp at hw
  | cons x xs ih =>
    rw [unfoldProgram]
    rcases List.mem_cons.mp hw with h | h
    · subst x
      obtain ⟨a,ha⟩ := shape xs
      exact ⟨program xs ++ roundTrip w, a, by simp [ha]⟩
    · obtain ⟨p,a,ha⟩ := ih h
      exact ⟨program xs ++ roundTrip x ++ roundTrip x ++ p,a,by simp [ha]⟩

-- Reverse at the cut after p ++ roundTrip w ++ a. The observed edge word
-- is the entire program, followed by the selected outward and return walk.
theorem hidden (ws : List (Word V)) (w : Word V) (hw : w ∈ ws) :
    ∃ p a, program ws = p ++ roundTrip w ++ a ++ back a ∧
      (p ++ roundTrip w ++ a) ++ back (roundTrip w ++ a) =
        program ws ++ w ++ back w := by
  obtain ⟨p,a,h⟩ := suffix ws w hw
  refine ⟨p,a,h,?_⟩
  rw [h, back_cat, symmetric]
  simp only [roundTrip, List.append_assoc]

#print axioms hidden
end Hidden
