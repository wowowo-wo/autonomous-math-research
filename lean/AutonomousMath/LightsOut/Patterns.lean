import Reduce71
namespace Boyles.Lift

def two (x : Int) := decide (x%2≠0)
def three (x : Int) := decide (x%3≠0)
def stripe (a : Bool) : Board := fun x y => a && three x && two y
def pattern (a b : Bool) : Board := add (stripe a) (fun x y => stripe b y x)

theorem twoStep (x : Int) : two (x+1)=two (x-1) := by
  unfold two
  rw [show (x+1)%2=(x-1)%2 by omega]

theorem threeStep (x : Int) : (three (x+1) ^^ three (x-1))=three x := by
  unfold three
  by_cases a : (x+1)%3=0
  · simp [a,show (x-1)%3≠0 by omega,show x%3≠0 by omega]
  by_cases b : (x-1)%3=0
  · simp [a,b,show x%3≠0 by omega]
  simp [a,b,show x%3=0 by omega]

theorem stripeEq (a : Bool) : Eqn 1 (stripe a) := by
  unfold Eqn
  funext x y
  simp only [add,X,Y,stripe,twoStep y,Bool.xor_self,Bool.xor_false]
  cases a <;> cases h : two y <;> simp [threeStep]

theorem patternEq (a b : Bool) : Eqn 1 (pattern a b) := by
  let t : Board := fun x y => stripe b y x
  have eq : Eqn 1 t := by
    funext x y
    change (Y 1 (stripe b) y x ^^ X 1 (stripe b) y x)=stripe b y x
    rw [Bool.xor_comm]
    exact congrFun (congrFun (stripeEq b) y) x
  change add (X 1 (add (stripe a) t)) (Y 1 (add (stripe a) t))=_
  rw [distX,distY]
  have perm (i j k l : Board) : add (add i j) (add k l)=add (add i k) (add j l) := by
    funext x y;exact shuffle _ _ _ _
  rw [perm]
  unfold Eqn at eq
  have v := stripeEq a
  unfold Eqn at v
  rw [v,eq];rfl

def crop (m : Int) (f : Board) : Board := fun i j =>
  if 0<i ∧ i<m ∧ 0<j ∧ j<m then f i j else false

def solution (j : Nat) (a b : Bool) := crop (edge j) (pattern a b)

theorem rim (j : Nat) (a b : Bool) (x : Int) (h : x=0 ∨ x=edge j) :
    pattern a b x=fun _ => false := by
  obtain ⟨k,e⟩ := offset j
  have t : two x=false := by simp [two,show x%2=0 by omega]
  have u : three x=false := by simp [three,show x%3=0 by omega]
  funext y
  simp [pattern,add,stripe,t,u]

theorem cropEq (j : Nat) (a b : Bool) (x y : Int)
    (u : 0≤x) (v : x≤edge j) (s : 0≤y) (t : y≤edge j) :
    solution j a b x y=pattern a b x y := by
  unfold solution crop
  split
  · rfl
  by_cases q : x=0 ∨ x=edge j
  · rw [rim j a b _ q]
  have k : pattern a b x y=pattern b a y x := Bool.xor_comm _ _
  rw [k,rim j b a y (by omega)]

theorem works (j : Nat) (a b : Bool) : QuietSquare (edge j) (solution j a b) := by
  constructor
  · intro i k n
    unfold Inside at n
    unfold solution crop
    split <;> first | rfl | omega
  intro x y p q
  unfold Inside at p q
  simp only [add,X,Y]
  rw [cropEq j a b (x+1) y (by omega) (by omega) (by omega) (by omega),
    cropEq j a b (x-1) y (by omega) (by omega) (by omega) (by omega),
    cropEq j a b x (y+1) (by omega) (by omega) (by omega) (by omega),
    cropEq j a b x (y-1) (by omega) (by omega) (by omega) (by omega),
    cropEq j a b x y (by omega) (by omega) (by omega) (by omega)]
  exact congrFun (congrFun (patternEq a b) x) y

#print axioms works
end Boyles.Lift
