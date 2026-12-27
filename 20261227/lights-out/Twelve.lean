import Descent
namespace Boyles.Lift

variable {f : Board} {p q : Int}

theorem changeRadius (a : Px p f) (b : Py p f) (t : Eqn (q+p) f) : Eqn q f := by
  have x : X (q+p) f=X q f := by
    funext i j
    unfold X
    rw [←Int.add_assoc,a,←a (i-(q+p)) j,show i-(q+p)+p=i-q by omega]
  have y : Y (q+p) f=Y q f := by
    funext i j
    unfold Y
    rw [←Int.add_assoc,b,←b i (j-(q+p)),show j-(q+p)+p=j-q by omega]
  unfold Eqn at *
  rw [x,y] at t
  exact t

theorem shiftRadius (a : Px p f) (b : Py p f) (k : Nat) (t : Eqn (q+p*(k:Int)) f) :
    Eqn q f := by
  induction k with
  | zero => simpa using t
  | succ k ih =>
    rw [show q+p*((k+1:Nat):Int)=q+p*(k:Int)+p by grind] at t
    exact ih (changeRadius a b t)

theorem powers (h : Eqn 1 f) (k : Nat) : Eqn (4*((4^k:Nat):Int)) f := by
  induction k with
  | zero => exact twice (twice h)
  | succ k ih =>
    have t := twice (twice ih)
    rw [show 4*((4^(k+1):Nat):Int)=2*(2*(4*((4^k:Nat):Int))) by
      rw [Nat.pow_succ,Int.natCast_mul];omega]
    exact t

def period (j : Nat) : Int := 4*((3^j:Nat):Int)

theorem descend (j : Nat) (h : Eqn 1 f) (a : Px (period (j+2)) f) (b : Py (period (j+2)) f) :
    Px (period (j+1)) f ∧ Py (period (j+1)) f := by
  let p := period (j+1)
  have m : period (j+2)=3*p := by
    unfold p period
    rw [Nat.pow_succ 3 (j+1),Int.natCast_mul];omega
  rw [m] at a b
  obtain ⟨u,v,l,r⟩ := lifts j
  have h1 := powers h (3^j)
  have h2 := powers h (2*3^j)
  rw [l] at h1
  rw [r] at h2
  have z : Eqn (4+p) f := by
    apply shiftRadius a b u
    suffices e : 4+p+3*p*(u:Int)=4*((1+3^(j+1)+3^(j+2)*u:Nat):Int) by rw [e];exact h1
    unfold p period
    rw [Nat.pow_succ 3 (j+1)]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind
  have w : Eqn (4-p) f := by
    apply shiftRadius a b (v+1)
    suffices e : 4-p+3*p*((v+1:Nat):Int)=4*((1+2*3^(j+1)+3^(j+2)*v:Nat):Int) by rw [e];exact h2
    unfold p period
    rw [Nat.pow_succ 3 (j+1)]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind
  obtain ⟨x,y⟩ := vanished a b (twice (twice h)) z w
  have t := dropX (3^(j+1)) (p:=p) (f:=fun i j => f j i) rfl (fun i j => b j i)
    (by funext i j;exact congrFun (congrFun y j) i)
  exact ⟨dropX (3^(j+1)) rfl a x,fun i j => t j i⟩

theorem periodTwelve (j : Nat) (h : Eqn 1 f) (a : Px (period (j+1)) f) (b : Py (period (j+1)) f) :
    Px 12 f ∧ Py 12 f := by
  induction j with
  | zero => exact ⟨a,b⟩
  | succ j ih =>
    obtain ⟨x,y⟩ := descend j h a b
    exact ih x y

#print axioms periodTwelve
end Boyles.Lift
