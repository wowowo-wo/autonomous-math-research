import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! # Walks and colorings of shift graphs -/
namespace ShiftGraphs
variable {A : Type}
abbrev Word (A : Type) := ℕ → A
def Valid (D : A → A → Prop) (n : ℕ) (x : Word A) : Prop :=
  ∀ i : ℕ, i+1 < n → D (x i) (x (i+1))
def Jump (D : A → A → Prop) (j : ℕ) (a b : A) : Prop :=
  ∃ x : Word A, Valid D (j+1) x ∧ x 0 = a ∧ x j = b
def Proper (D : A → A → Prop) (j P : ℕ) : Prop :=
  ∃ c : A → Fin P, ∀ a b, Jump D j a b → c a = c b → a = b
def tower : ℕ → ℕ
| 0 => 1
| k+1 => 2 ^ tower k
def Slide (n : ℕ) (x y : Word A) : Prop :=
  ∀ i : ℕ, i+1 < n → y i = x (i+1)
def Serial (D : A → A → Prop) : Prop :=
  ∀ a, (∃ b, D b a) ∧ (∃ b, D a b)

inductive Path (D : A → A → Prop) (n : ℕ) (x : Word A) :
    Word A → ℕ → ℤ → Prop
| stay {y} (vx : Valid D n x) (e : ∀ i : ℕ, i < n → x i = y i) : Path D n x y 0 0
| right {y z l d} (p : Path D n x y l d) (vz : Valid D n z) (s : Slide n y z) :
    Path D n x z (l+1) (d+1)
| left {y z l d} (p : Path D n x y l d) (vz : Valid D n z) (s : Slide n z y) :
    Path D n x z (l+1) (d-1)

def Near (D : A → A → Prop) (n r : ℕ) (x y : Word A) : Prop :=
  ∃ l d, l ≤ r ∧ Path D n x y l d

def Chain {B : Type} (D : A → A → Prop) (n r : ℕ) (c : Word A → B) :=
  Relation.ReflTransGen (fun x y => Near D n r x y ∧ c x = c y)

def Good {B : Type} (D : A → A → Prop) (n r C : ℕ) (c : Word A → B) : Prop :=
  ∀ x y, Valid D n x → Chain D n r c x y → Near D n C x y

def Colors (D : A → A → Prop) (n r C q : ℕ) : Prop :=
  ∃ c : Word A → Fin q, Good D n r C c

end ShiftGraphs
