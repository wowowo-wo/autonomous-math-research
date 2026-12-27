import Lift
namespace Boyles.Lift

abbrev Board := Int → Int → Bool
def add (f g : Board) : Board := fun i j => f i j ^^ g i j
def zero : Board := fun _ _ => false
def X (p : Int) (f : Board) : Board := fun i j => f (i+p) j ^^ f (i-p) j
def Y (p : Int) (f : Board) : Board := fun i j => f i (j+p) ^^ f i (j-p)
def Eqn (p : Int) (f : Board) := add (X p f) (Y p f)=f
def Px (p : Int) (f : Board) := ∀ i j, f (i+p) j=f i j
def Py (p : Int) (f : Board) := ∀ i j, f i (j+p)=f i j

theorem flip4 (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d))=((a ^^ d) ^^ (c ^^ b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem shuffle (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xx (p q : Int) (f : Board) :
    X p (X q f)=add (X (q+p) f) (X (q-p) f) := by
  funext i j
  simp only [X,add]
  rw [show i+p+q=i+(q+p) by omega,show i+p-q=i-(q-p) by omega,
    show i-p+q=i+(q-p) by omega,show i-p-q=i-(q+p) by omega]
  exact flip4 _ _ _ _

theorem yy (p q : Int) (f : Board) :
    Y p (Y q f)=add (Y (q+p) f) (Y (q-p) f) := by
  funext i j
  simp only [Y,add]
  rw [show j+p+q=j+(q+p) by omega,show j+p-q=j-(q-p) by omega,
    show j-p+q=j+(q-p) by omega,show j-p-q=j-(q+p) by omega]
  exact flip4 _ _ _ _

theorem xy (p q : Int) (f : Board) : X p (Y q f)=Y q (X p f) := by
  funext i j; simp only [X,Y];exact shuffle _ _ _ _

theorem commuteX (p q : Int) (f : Board) : X p (X q f)=X q (X p f) := by
  rw [xx,xx,Int.add_comm q p]
  have t : X (q-p) f=X (p-q) f := by
    funext i j
    unfold X
    rw [show i+(q-p)=i-(p-q) by omega,show i-(q-p)=i+(p-q) by omega,Bool.xor_comm]
  rw [t]

theorem distX (p : Int) (f g : Board) : X p (add f g)=add (X p f) (X p g) := by
  funext i j;simp only [X,add];exact shuffle _ _ _ _

theorem distY (p : Int) (f g : Board) : Y p (add f g)=add (Y p f) (Y p g) := by
  funext i j;simp only [Y,add];exact shuffle _ _ _ _

theorem preserve {f : Board} {q : Int} (h : Eqn q f) (p : Int) : Eqn q (X p f) := by
  unfold Eqn at *
  rw [commuteX q p,←xy,←distX,h]

theorem equalParts {a b c d : Board} (e : add a b=add c d) : add a c=add b d := by
  funext i j
  have t := congrFun (congrFun e i) j
  simp only [add] at t ⊢
  revert t
  generalize a i j=x;generalize b i j=y;generalize c i j=z;generalize d i j=w
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem cross {p q : Int} {f : Board} (u : Eqn (q+p) f) (v : Eqn (q-p) f) :
    X p (X q f)=Y p (Y q f) := by
  rw [xx,yy]
  exact equalParts (u.trans v.symm)

theorem twice {f : Board} {q : Int} (h : Eqn q f) : Eqn (2*q) f := by
  have z : add (X q (X q f)) (Y q (Y q f))=f := by
    have canc (a b c : Board) : add (add a b) (add b c)=add a c := by
      funext i j
      simp only [add]
      generalize a i j=x;generalize b i j=y;generalize c i j=z
      cases x <;> cases y <;> cases z <;> rfl
    unfold Eqn at h
    have t := congrArg (fun g => add (X q g) (Y q g)) h
    change add (X q (add (X q f) (Y q f))) (Y q (add (X q f) (Y q f)))=add (X q f) (Y q f) at t
    rw [distX,distY,xy,canc] at t
    exact t.trans h
  rw [xx,yy,Int.sub_self,show q+q=2*q by omega] at z
  unfold Eqn
  have ax (a : Board) : add a (X 0 f)=a := by funext i j;simp [add,X]
  have ay (a : Board) : add a (Y 0 f)=a := by funext i j;simp [add,Y]
  rw [ax,ay] at z
  exact z

#print axioms twice
end Boyles.Lift
