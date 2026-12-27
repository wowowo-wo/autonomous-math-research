import R008Trees
namespace Cooling63.Comb
variable (p : Params)

def ix (x : Nat) : Nat := if x+4 ≤ 4*p.s then x/2 else x-(2*p.s-1)

theorem ixBound (x : Nat) (h : Leaf p x) : 1 ≤ ix p x ∧ ix p x ≤ p.m - 2*p.s := by
  have := p.ok
  unfold Leaf at h
  unfold ix
  split <;> omega

theorem ixStrict (x y : Nat) (a : Leaf p x) (b : Leaf p y) (lt : x<y) :
    ix p x < ix p y := by
  unfold Leaf at a b
  unfold ix
  split <;> split <;> omega

def code (u : Point p) : Nat :=
  if u.val.2=0 then u.val.1 else p.m + ix p u.val.1

def n : Nat := p.m+1-p.s

theorem cover : CoverBound (V:=Point p) (2*n p-1) := by
  have := p.ok
  have := p.size
  refine ⟨code p, ?_, ?_⟩
  · intro u
    have := u.property.1
    unfold code n
    rcases u.property.2 with e | ⟨e,l⟩
    · rw [ite_eq_left e]; omega
    have := ixBound p _ l
    rw [ite_eq_right (show u.val.2 ≠ 0 by omega)]; omega
  intro u v e
  have := u.property.1
  have := v.property.1
  unfold code at e
  rcases u.property.2 with a | ⟨a,la⟩ <;> rcases v.property.2 with b | ⟨b,lb⟩
  · rw [ite_eq_left a,ite_eq_left b] at e
    exact Subtype.ext (Prod.ext e (by omega))
  · have := ixBound p _ lb
    rw [ite_eq_left a,ite_eq_right (show v.val.2 ≠ 0 by omega)] at e
    omega
  · have := ixBound p _ la
    rw [ite_eq_left b,ite_eq_right (show u.val.2 ≠ 0 by omega)] at e
    omega
  · rw [ite_eq_right (show u.val.2 ≠ 0 by omega),ite_eq_right (show v.val.2 ≠ 0 by omega)] at e
    apply Subtype.ext; apply Prod.ext
    · by_cases lt : u.val.1 < v.val.1
      · have := ixStrict p _ _ la lb lt; omega
      by_cases gt : v.val.1 < u.val.1
      · have := ixStrict p _ _ lb la gt; omega
      omega
    · omega

def bump (i : Nat) := if i=0 then 0 else min p.s (i/3+1)
def pos (i : Nat) := if i+1 ≥ n p then p.m else i+bump p i

theorem posBd (i : Nat) : pos p i ≤ p.m := by
  unfold pos n bump
  split
  · omega
  split <;> omega

def site (x : Nat) (bd : x ≤ p.m) : Point p :=
  ⟨(x,if Leaf p x then 1 else 0),bd,by
    change (if Leaf p x then 1 else 0) = 0 ∨
      (if Leaf p x then 1 else 0) = 1 ∧ Leaf p x
    split <;> simp_all⟩

def first (i : Nat) := site p (pos p i) (posBd p i)

theorem bumpMono (i j : Nat) (ij : i<j) : bump p i ≤ bump p j := by
  unfold bump; split <;> split <;> omega

theorem skip (i : Nat) (hi : i+1 < n p) (notleaf : ¬Leaf p (i+bump p i)) :
    i=0 ∨ (i%3=1 ∧ 1+i/3 ≤ p.s ∧ bump p i = 1+i/3) := by
  have := p.ok
  have := p.size
  unfold n at hi
  unfold Leaf bump at notleaf
  unfold bump
  by_cases h : i=0
  · exact Or.inl h
  simp only [ite_eq_right h] at notleaf ⊢
  omega

theorem strictBump (i j : Nat) (ij : i<j) (hi : j+1<n p)
    (e : ¬ Leaf p (i+bump p i)) (f : ¬ Leaf p (j+bump p j)) : bump p i < bump p j := by
  have a := skip p i (by omega) e
  have b := skip p j hi f
  rcases a with a | a
  · subst i; have : bump p 0 = 0 := by simp [bump]
    omega
  omega

theorem firstWitness : Witness (graph p).d (n p) (first p) := by
  intro i j ij jn
  have mono := bumpMono p i j ij
  have left : pos p i = i + bump p i := by unfold pos; split <;> omega
  have lim : bump p i ≤ p.s := by unfold bump; split <;> omega
  have sep : pos p i < pos p j := by
    rw [left]
    unfold pos
    unfold n at *
    split <;> omega
  have ne : first p i ≠ first p j := by
    intro eq
    have := congrArg (fun x : Point p => x.val.1) eq
    change pos p i = pos p j at this
    omega
  change min j (n p-2) < i + D p (first p i) (first p j)
  rw [D,ite_eq_right ne]
  dsimp only [first,site]
  by_cases last : j+1=n p
  · have right : pos p j = p.m := by unfold pos; split <;> omega
    unfold n at *
    omega
  have right : pos p j = j+bump p j := by unfold pos; split <;> omega
  rw [left,right]
  split
  · omega
  · next li =>
    split
    · omega
    · next lj =>
      have := strictBump p i j ij (by omega) li lj
      omega

theorem exactBase : Exact (graph p).d (n p) := by
  refine ⟨?_,first p,firstWitness p⟩
  intro q f w
  have := count (graph p) (cover p) w
  have := p.ok
  have := p.size
  unfold n at *
  omega

#print axioms exactBase
end Cooling63.Comb
