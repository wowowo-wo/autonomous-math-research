import Basis71
import Boyles
namespace Boyles.Lift

variable {n : Nat} {f : Board} {B : Nat → BitVec n}
def Supported (n : Nat) (f : Board) :=
  ∀ i j, ¬(Inside ((n:Int)+1) i ∧ Inside ((n:Int)+1) j) → f i j=false
def RowsOf (f : Board) (B : Nat → BitVec n) :=
  ∀ i : Nat, i≤n+1 → ∀ j : Nat, f i ((j:Int)+1)=(B i).getLsbD j

def pack (n : Nat) (f : Board) (i : Nat) : BitVec n :=
  BitVec.cast List.length_ofFn
    (BitVec.ofBoolListLE (List.ofFn fun j : Fin n => f i ((j.val:Int)+1)))

def grid (B : Nat → BitVec n) : Board :=
  fun i j => if 0<i ∧ i≤n ∧ 0<j then (B i.toNat).getLsbD (j-1).toNat else false

theorem packRows (s : Supported n f) : RowsOf f (pack n f) := by
  intro i _ j
  rw [pack,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split
  · rfl
  exact s _ _ (by unfold Inside;omega)

theorem supportGrid (B : Nat → BitVec n) : Supported n (grid B) := by
  intro i j m
  unfold grid
  split
  · apply BitVec.getLsbD_of_ge;unfold Inside at m;omega
  rfl

theorem gridRows (h : Quiet B) : RowsOf (grid B) B := by
  intro i hi j
  unfold grid
  split
  · simp
  next w =>
    rcases (show i=0 ∨ i=n+1 by omega) with rfl|rfl
    · simp [h.1]
    simp [h.2.1]

theorem parity (a b c d e : Bool) :
    ((((a ^^ b) ^^ c) ^^ d) ^^ e)=false ↔ ((e ^^ a) ^^ (d ^^ c))=b := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem localEq (s : Supported n f) (p : RowsOf f B) (i j : Nat) (u : i<n) (v : j<n) :
    (nextRow (B i) (B (i+1)) ^^^ B (i+2)).getLsbD j=false ↔
      add (X 1 f) (Y 1 f) ((i:Int)+1) ((j:Int)+1)=f ((i:Int)+1) ((j:Int)+1) := by
  have a : (decide (j<n) && !decide (j<1) && (B (i+1)).getLsbD (j-1))=f ((i:Int)+1) j := by
    cases j with
    | zero => simp [s ((i:Int)+1) 0 (by unfold Inside;omega)]
    | succ j =>
      have w := p (i+1) (by omega) j
      simp [v] at w ⊢
      exact w.symm
  simp only [nextRow,BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,a,parity,add,X,Y,Int.add_sub_cancel]
  rw [Nat.add_comm 1 j,←p i (by omega),←p (i+1) (by omega),←p (i+1) (by omega),
    ←p (i+2) (by omega)]
  simp [Int.add_assoc]

#print axioms localEq
end Boyles.Lift
