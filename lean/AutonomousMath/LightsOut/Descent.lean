import Radii
namespace Boyles.Lift

variable {f : Board} {p : Int}

theorem projX (a : Px (3*p) f) : X p (X p f)=X p f := by
  funext i j
  have l := a (i-p) j
  rw [show i-p+3*p=i+p+p by omega] at l
  have r := a (i-p-p) j
  rw [show i-p-p+3*p=i+p by omega] at r
  simp only [X,l,←r,Int.add_sub_cancel,Int.sub_add_cancel]
  generalize f i j=x;generalize f (i+p) j=y;generalize f (i-p) j=z
  cases x <;> cases y <;> cases z <;> rfl

theorem projY (a : Py (3*p) f) : Y p (Y p f)=Y p f := by
  have h : Px (3*p) (fun i j => f j i) := fun i j => a j i
  funext i j
  exact congrFun (congrFun (projX h) j) i

theorem commuteY (p q : Int) (f : Board) : Y p (Y q f)=Y q (Y p f) := by
  funext i j
  exact congrFun (congrFun (commuteX p q (fun i j => f j i)) j) i

theorem vanished {q : Int} (a : Px (3*p) f) (b : Py (3*p) f)
    (t : Eqn q f) (u : Eqn (q+p) f) (v : Eqn (q-p) f) :
    X p (X q f)=zero ∧ Y p (Y q f)=zero := by
  let C := X p (X q f)
  have same : C=Y p (Y q f) := cross u v
  have ex : X p C=C := by
    have z : C=X q (X p f) := commuteX p q f
    rw [z,commuteX p q,projX a]
  have ey : Y p C=C := by
    rw [same,commuteY p q f,commuteY p q,projY b]
  have E (w : Int) (h : Eqn w f) : Eqn w C := preserve (preserve h q) p
  have z := cross (E _ u) (E _ v)
  rw [commuteX p q,ex,commuteY p q,ey] at z
  have c : C=zero := by
    have s := E _ t
    unfold Eqn at s
    rw [z] at s
    exact s.symm.trans (by funext i j;simp [add,zero])
  exact ⟨c,same.symm.trans c⟩

theorem dropX (m : Nat) (pm : p=4*(m:Int)) (h : Px (3*p) f)
    (z : X p (X 4 f)=zero) : Px p f := by
  let g := X p f
  have a : X 4 g=zero := (commuteX _ _ _).trans z
  have b : Px 8 g := by
    intro i j
    have u := congrFun (congrFun a (i+4)) j
    simp only [X,zero,Int.add_sub_cancel] at u
    rw [show i+4+4=i+8 by omega] at u
    simpa using u
  have mult (k : Nat) : Px (8*(k:Int)) g := by
    induction k with
    | zero => simp [Px]
    | succ k ih =>
      intro i j
      rw [show i+8*((k+1:Nat):Int)=i+8*(k:Int)+8 by omega,b,ih]
  have w : X p g=zero := by
    funext i j
    have e := mult m (i-p) j
    rw [show i-p+8*(m:Int)=i+p by omega] at e
    simp [X,e,zero]
  have u : X p f=zero := (projX h).symm.trans w
  intro i j
  have e := congrFun (congrFun u (i-p)) j
  simp only [X,zero,Int.sub_add_cancel] at e
  rw [←show i-p-p+3*p=i+p by omega,h]
  exact Eq.symm (by simpa using e)

#print axioms vanished
#print axioms dropX
end Boyles.Lift
