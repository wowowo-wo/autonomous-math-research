import BoxBits
namespace Boyles.Lift

variable {n : Nat} {f : Board} {B : Nat → BitVec n}

theorem bitZero {i : Nat} : (0 : BitVec n).getLsbD i=false := BitVec.getLsbD_zero

theorem bitsIff (s : Supported n f) (p : RowsOf f B) :
    Quiet B ↔ QuietSquare ((n:Int)+1) f := by
  constructor
  · intro h
    refine ⟨s,?_⟩
    intro i j x y
    unfold Inside at x y
    obtain ⟨a,rfl⟩ : ∃ a : Nat, i=(a:Int)+1 := ⟨(i-1).toNat,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b : Nat, j=(b:Int)+1 := ⟨(j-1).toNat,by omega⟩
    apply (localEq s p a b (by omega) (by omega)).mp
    rw [h.2.2 a (by omega),bitZero]
  intro h
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro j _
    rw [bitZero,←p 0 (by omega)]
    exact s _ _ (by unfold Inside;omega)
  · apply BitVec.eq_of_getLsbD_eq
    intro j _
    rw [bitZero,←p (n+1) (by omega)]
    exact s _ _ (by unfold Inside;omega)
  intro i hi
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bitZero,localEq s p i j hi hj]
  exact h.2 _ _ (by unfold Inside;omega) (by unfold Inside;omega)

def Trivial (n : Nat) := ∀ f, QuietSquare ((n:Int)+1) f → f=zero

theorem trivialIff (n : Nat) : Trivial n ↔ Unique n := by
  constructor
  · intro t B q i hi
    have p := gridRows q
    have eq := t _ ((bitsIff (supportGrid B) p).mp q)
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    rw [←p _ (by omega),eq]
    exact bitZero.symm
  intro h f q
  have p := packRows (n:=n) q.1
  have u := h _ ((bitsIff q.1 p).mpr q)
  funext x y
  by_cases a : Inside ((n:Int)+1) x ∧ Inside ((n:Int)+1) y
  · unfold Inside at a
    obtain ⟨i,rfl⟩ : ∃ i : Nat, x=i := ⟨x.toNat,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j : Nat, y=(j:Int)+1 := ⟨(y-1).toNat,by omega⟩
    rw [p _ (by omega),u _ (by omega),bitZero]
    rfl
  exact q.1 _ _ a

abbrev Kernel (n : Nat) := {f : Board // QuietSquare ((n:Int)+1) f}

def blank (n : Nat) : Kernel n := ⟨zero,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem example52 : ¬∃ F : Kernel 56 → Kernel 3248, ∀ y, ∃ x, F x=y := by
  rintro ⟨F,h⟩
  apply nonunique3248
  apply (trivialIff _).mp
  intro f q
  obtain ⟨x,a⟩ := h ⟨f,q⟩
  obtain ⟨y,b⟩ := h (blank _)
  have t := (trivialIff _).mpr unique56
  have xy : x=y := Subtype.ext ((t _ x.property).trans (t _ y.property).symm)
  exact congrArg Subtype.val (a.symm.trans ((congrArg F xy).trans b))

theorem conjecture52_false : ¬ (∀ a k : Nat, a%2=1 → ¬21 ∣ a → 0<k →
    ∃ F : Kernel (a-1) → Kernel (a^k-1), ∀ y, ∃ x, F x=y) := by
  intro h
  exact example52 (h 57 2 (by decide) (by decide) (by decide))

#print axioms bitsIff
#print axioms trivialIff
#print axioms conjecture52_false
end Boyles.Lift
