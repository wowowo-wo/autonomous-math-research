import Reflect
namespace Boyles.Lift

structure Row where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq

def row (f : Board) (i : Int) : Row := ⟨f i 1,f i 2,f i 3,f i 4,f i 5⟩
def nilRow : Row := ⟨false,false,false,false,false⟩
def step (x y : Row) : Row :=
  ⟨y.a ^^ x.a ^^ y.b, y.b ^^ x.b ^^ y.c ^^ y.a, y.c ^^ x.c ^^ y.d ^^ y.b,
   y.d ^^ x.d ^^ y.e ^^ y.c, y.e ^^ x.e ^^ y.d⟩

def closed (x : Row) : Bool :=
  let y := step nilRow x
  let z := step x y
  let w := step y z
  let t := step z w
  decide (step w t=nilRow)

theorem firstTwo (x : Row) (h : closed x=true) :
    x=⟨x.a,x.b,x.a ^^ x.b,x.b,x.a⟩ := by
  revert h
  obtain ⟨a,b,c,d,e⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem push (w x y z t : Bool) (eq : ((w ^^ x) ^^ (y ^^ z))=t) :
    w=(t ^^ x ^^ y ^^ z) := by
  revert eq
  cases w <;> cases x <;> cases y <;> cases z <;> cases t <;> decide

variable {f : Board}

theorem propagate (u : Eqn 1 f) (i j : Int) :
    f (i+1) j=(f i j ^^ f (i-1) j ^^ f i (j+1) ^^ f i (j-1)) :=
  push _ _ _ _ _ (congrFun (congrFun u i) j)

theorem next (u : Eqn 1 f) (l : ∀ i, f i 0=false) (r : ∀ i, f i 6=false) (i : Int) :
    row f (i+1)=step (row f (i-1)) (row f i) := by
  unfold row step
  rw [propagate u i 1,propagate u i 2,propagate u i 3,propagate u i 4,propagate u i 5]
  have a : f i (1-1)=false := l i
  have b : f i (5+1)=false := r i
  rw [a,b,Bool.xor_false,Bool.xor_false]
  rfl

theorem constraint (u : Eqn 1 f) (l : ∀ i, f i 0=false) (r : ∀ i, f i 6=false)
    (b : ∀ j, f 0 j=false) (t : ∀ j, f 6 j=false) : closed (row f 1)=true := by
  have y : row f 0=nilRow := by simp [row,b,nilRow]
  have z : row f 6=nilRow := by simp [row,t,nilRow]
  have eq (i : Nat) :
      row f ((i:Int)+2)=step (row f i) (row f ((i:Int)+1)) := by
    have h := next u l r ((i:Int)+1)
    rwa [Int.add_sub_cancel,Int.add_assoc] at h
  have p : row f 2=step nilRow (row f 1) := by rw [←y];exact eq 0
  have q : row f 3=step (row f 1) (row f 2) := eq 1
  have s : row f 4=step (row f 2) (row f 3) := eq 2
  have v : row f 5=step (row f 3) (row f 4) := eq 3
  have w : row f 6=step (row f 4) (row f 5) := eq 4
  unfold closed
  simp only [←p,←q,←s,←v,←w,z,decide_eq_true_eq]

#print axioms constraint
#print axioms firstTwo
end Boyles.Lift
