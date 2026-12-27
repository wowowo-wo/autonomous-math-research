import ScanAll65
namespace Cooling65.Packing.Clock

-- Sequential execution, charging one tick for each fixed straight-line block.
abbrev Meter (α : Type) := α × Nat

variable {α β : Type}

def visit (f : α → Meter β) : List α → Meter (List β)
  | [] => ([],1)
  | i::l =>
    let x := f i
    let y := visit f l
    (x.1::y.1,x.2+y.2+1)

theorem visitEq (f : α → Meter β) (l : List α) :
    (visit f l).1=l.map (fun i => (f i).1) := by
  induction l <;> simp_all [visit]

theorem visitTime (f : α → Meter β) (l : List α) (m : Nat)
    (h : ∀ i∈l, (f i).2≤m) : (visit f l).2 ≤ l.length*(m+1)+1 := by
  induction l with
  | nil => simp [visit]
  | cons a l ih =>
    have := ih (fun i u => h i (by simp [u]))
    have := h a (by simp)
    simp only [visit,List.length_cons,Nat.succ_mul];omega

def test (f : α → Meter Bool) : List α → Meter Bool
  | [] => (false,1)
  | i::l =>
    let x := f i
    let y := test f l
    (x.1 || y.1,x.2+y.2+1)

theorem testEq (f : α → Meter Bool) (l : List α) :
    (test f l).1=l.any (fun i => (f i).1) := by
  induction l <;> simp_all [test]

theorem testTime (f : α → Meter Bool) (l : List α) (m : Nat)
    (h : ∀ i∈l, (f i).2≤m) : (test f l).2 ≤ l.length*(m+1)+1 := by
  induction l with
  | nil => simp [test]
  | cons a l ih =>
    have := ih (fun i u => h i (by simp [u]))
    have := h a (by simp)
    simp only [test,List.length_cons,Nat.succ_mul];omega

def choose (f : α → Option β) : List α → Meter (List β)
  | [] => ([],1)
  | a::l =>
    let y := choose f l
    match f a with
    | none => (y.1,y.2+1)
    | some b => (b::y.1,y.2+1)

theorem chooseSpec (f : α → Option β) (l : List α) :
    (choose f l).1=l.filterMap f ∧ (choose f l).2=l.length+1 := by
  induction l with
  | nil => simp [choose]
  | cons a l ih => cases ha : f a <;> simp [choose,ha,ih]

def insert (a : Nat) : List Nat → Meter (List Nat)
  | [] => ([a],1)
  | b::l =>
    if a≤b then (a::b::l,1) else
    let t := insert a l
    (b::t.1,t.2+1)

theorem insertSpec (a : Nat) (l : List Nat) :
    (insert a l).1=push a l ∧ (insert a l).2≤l.length+1 := by
  induction l with
  | nil => simp [insert,push]
  | cons b l ih =>
    by_cases t : a≤b <;> simp [insert,push,t,ih]

def order : List Nat → Meter (List Nat)
  | [] => ([],1)
  | a::l =>
    let t := order l
    let u := insert a t.1
    (u.1,t.2+u.2+1)

theorem orderSpec (l : List Nat) :
    (order l).1=sorted l ∧ (order l).2≤l.length*(l.length+2)+1 := by
  induction l with
  | nil => simp [order,sorted]
  | cons a l ih =>
    have w := (insertSpec a (sorted l)).2
    rw [(sortedPerm l).length_eq] at w
    simp only [order,sorted,ih.1,(insertSpec _ _).1,List.length_cons,Nat.succ_mul,Nat.mul_succ]
    exact ⟨trivial,by simp only [Nat.mul_add] at *;omega⟩

def suffix (xs : List Nat) (k : Nat) : Meter (List Nat) :=
  (xs.drop (xs.length-k),xs.length+min xs.length (xs.length-k)+2)

theorem suffixTime (xs : List Nat) (k : Nat) : (suffix xs k).2≤2*xs.length+2 := by
  simp only [suffix];omega

#print axioms orderSpec
#print axioms testTime
end Cooling65.Packing.Clock
