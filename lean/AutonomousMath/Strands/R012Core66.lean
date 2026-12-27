import R012Boundary
namespace Strand
inductive Cell where
 | E | A | B | C | L | R
 deriving DecidableEq, BEq, Inhabited, Repr, Hashable
open Cell
def cells := [E,A,B,C,L,R]
theorem covered (x : Cell) : x ∈ cells := by cases x <;> simp [cells]

def kind : Cell → Nat
 | E => 1
 | L | R => 2
 | _ => 0

def left : Cell → Bool
 | A | C | L => true
 | _ => false
def right : Cell → Bool
 | B | C | R => true
 | _ => false

def turn (r : Nat) (x y : Cell) := r.testBit (3*kind x+kind y)
def make (l r b : Bool) : Option Cell :=
  match l,r,b with
  | false,false,_ => some E
  | true,true,true => none
  | true,true,false => some C
  | true,false,true => some R
  | true,false,false => some A
  | false,true,true => some L
  | false,true,false => some B

def next (r : Nat) (x y : Cell) : Option Cell :=
  make (right x) (left y) (turn r x y)

def move : Cell → Int
 | L => 1
 | R => -1
 | _ => 0

def Per {α : Type} (p : Nat) (x : Nat → α) := ∀ t, x (t+p) = x t

structure Edge (r p : Nat) where
 row : Nat → Nat → Cell
 per : ∀ i, Per p (fun t => row t i)
 bound : ∀ t, ∃ k, ∀ i ≥ k, row t i = E
 last : ∀ t, row t 0 ≠ E
 endStep : ∀ t, next r (row t 0) E = some (if right (row t 0) then row (t+1) 0 else E)
 step : ∀ t i, next r (row t (i+1)) (row t i) =
    some (if right (row t 0) then row (t+1) (i+1) else row (t+1) i)
end Strand
