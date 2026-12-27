import R008Base
namespace Cooling63.Comb
variable (p : Params)

theorem height (u : Point p) : u.val.2 ≤ u.val.1 ∧ u.val.1+u.val.2 ≤ p.m := by
  have := u.property.1
  rcases u.property.2 with a | ⟨a,h⟩
  · omega
  unfold Leaf at h; omega

theorem diam (a b : Point p) : D p a b ≤ p.m := by
  have := height p a
  have := height p b
  unfold D; split <;> omega

def target (i : Nat) : Nat :=
  if i<2 then 0 else if 2*(i/2)+2 ≥ p.m then p.m else 2*(i/2)+1

theorem targetBd (i : Nat) : target p i ≤ p.m := by
  unfold target
  split
  · omega
  split <;> omega

def pt (i : Nat) := site p (target p i) (targetBd p i)

theorem targetSpec (i : Nat) (_hi : i ≤ p.m) :
    (target p i = 0 ∧ i<2) ∨
    (target p i = p.m ∧ 2 ≤ i ∧ p.m ≤ i+2 ∧ (p.m = i+2 → i%2=0)) ∨
    (target p i = 2*(i/2)+1 ∧ 2 ≤ i ∧ target p i+1 < p.m ∧ (pt p i).val.2 = 1) := by
  unfold pt
  dsimp only [site]
  unfold target
  split
  · next h => exact Or.inl ⟨rfl,h⟩
  split
  · right; left; omega
  right; right
  refine ⟨rfl,by omega,by omega,?_⟩
  have : Leaf p (2*(i/2)+1) := by unfold Leaf; omega
  rw [ite_eq_left this]

theorem targetSeparate (i j : Nat) (ij : i<j) (hi : j ≤ p.m)
    (ne : pt p i ≠ pt p j) :
    min j (p.m-1) < i + D p (pt p i) (pt p j) := by
  have x := targetSpec p i (by omega)
  have y := targetSpec p j hi
  have diff : target p i ≠ target p j := by
    intro e
    apply ne
    apply Subtype.ext
    dsimp only [pt,site]
    rw [e]
  rw [D,ite_eq_right ne]
  change min j (p.m-1) < i +
    ((target p i-target p j)+(target p j-target p i)+(pt p i).val.2+(pt p j).val.2)
  omega

variable {W : Type} [DecidableEq W] (H : W → W → Prop) [DecidableRel H]

def second (a b c : W) (i : Nat) : W :=
  if i=p.m then c else if i%2=0 then a else b

theorem sameCopy (a b c : W) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hab : ¬H a b) (hac : ¬H a c) (i j : Nat) (ij : i<j) (hi : j ≤ p.m)
    (e : pt p i = pt p j) :
    min j (p.m-1) < i + lex (graph p) H (pt p i, second p a b c i)
      (pt p j, second p a b c j) := by
  have x := targetSpec p i (by omega)
  have y := targetSpec p j hi
  have size := p.size
  have same : target p i = target p j := congrArg (fun q : Point p => q.val.1) e
  have pat : (i%2=0 ∧ j=i+1) ∨ (i%2=0 ∧ j=i+2 ∧ j=p.m) ∨
      (i%2=1 ∧ j=i+1 ∧ j=p.m) := by omega
  simp only [lex,e,ite_true,second,ite_eq_right (show i ≠ p.m by omega)]
  by_cases jm : j=p.m
  · rw [ite_eq_left jm]
    by_cases even : i%2=0
    · simp [even,ac,hac]; omega
    simp [even,bc]
    split <;> omega
  have even : i%2=0 := by omega
  have odd : ¬j%2=0 := by omega
  simp [jm,even,odd,ab,hab]
  omega

theorem exactProduct (a b c : W) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hab : ¬H a b) (hac : ¬H a c) :
    Exact (lex (graph p) H) (p.m+1) := by
  constructor
  · intro q f w
    by_cases tiny : q ≤ 1
    · omega
    have size := p.size
    have far := w 0 (q-1) (by omega) (by omega)
    have bd : lex (graph p) H (f 0) (f (q-1)) ≤ p.m :=
      (lex_formula _ _ _ _ _).mpr ⟨diam p _ _,fun _ => Or.inl size⟩
    omega
  refine ⟨fun i => (pt p i,second p a b c i),?_⟩
  intro i j ij hi
  rw [show p.m+1-2=p.m-1 by omega]
  by_cases e : pt p i=pt p j
  · exact sameCopy p H a b c ab ac bc hab hac i j ij (by omega) e
  simp only [lex,ite_eq_right e]
  exact targetSeparate p i j ij (by omega) e

#print axioms exactProduct
end Cooling63.Comb
