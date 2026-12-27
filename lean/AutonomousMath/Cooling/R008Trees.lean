import R008Counting
namespace Cooling63

-- Finite tree certificate: a strictly lower rank neighbour is unique.
-- A cycle would give two at its vertex of largest rank.
def Tree {V : Type} (G : Space V) : Prop :=
  ∃ rank : V → Nat, (∀ a b, G.d a b = 1 → rank a ≠ rank b) ∧
    ∀ x a b, G.d a x = 1 → G.d b x = 1 → rank a < rank x → rank b < rank x → a = b

theorem Tree.tf {V : Type} {G : Space V} (t : Tree G) : TriangleFree G := by
  obtain ⟨r,ne,uniq⟩ := t
  intro x u y xy xu uy
  have := G.sep _ _ xy
  by_cases e : G.d x y = 1
  · have a := ne _ _ xu
    have b := ne _ _ uy
    have c := ne _ _ e
    have ux : G.d u x = 1 := by rw [G.sym]; exact xu
    have yu : G.d y u = 1 := by rw [G.sym]; exact uy
    have yx : G.d y x = 1 := by rw [G.sym]; exact e
    exfalso
    by_cases p : r x < r u ∧ r y < r u
    · exact xy (uniq u x y xu yu p.1 p.2)
    by_cases q : r x < r y
    · exact a (by rw [uniq y x u e uy q (by omega)])
    have := uniq x u y ux yx (by omega) (by omega)
    exact b (by rw [this])
  omega

namespace Comb
structure Params where
  m : Nat
  s : Nat
  size : 2 ≤ m
  ok : 4*s ≤ m+4

variable (p : Params)

def Leaf (x : Nat) : Prop :=
  0 < x ∧ x < p.m ∧ (p.s = 0 ∨
    (1 < x ∧ (4*p.s ≤ x+3 ∨ (x%2 = 1 ∧ x+1 < p.m))))

instance (x : Nat) : Decidable (Leaf p x) := by unfold Leaf; infer_instance

def Allowed (x : Nat × Nat) := x.1 ≤ p.m ∧ (x.2=0 ∨ x.2=1 ∧ Leaf p x.1)
abbrev Point := {x : Nat × Nat // Allowed p x}

def stem (x : Nat) (h : x ≤ p.m) : Point p := ⟨(x,0),h,Or.inl rfl⟩
def D (u v : Point p) : Nat :=
  if u=v then 0 else (u.val.1-v.val.1)+(v.val.1-u.val.1)+u.val.2+v.val.2

theorem flag (v : Point p) : v.val.2 ≤ 1 := by
  rcases v.property.2 with h | ⟨h,_⟩ <;> omega

theorem neq {a b : Point p} (e : a ≠ b) :
    a.val.1 ≠ b.val.1 ∨ a.val.2 ≠ b.val.2 := by
  by_cases h : a.val.1 = b.val.1
  · exact Or.inr (fun z => e (Subtype.ext (Prod.ext h z)))
  exact Or.inl h

theorem zero (v w : Point p) : D p v w = 0 ↔ w=v := by
  by_cases e : v=w
  · subst w; simp [D]
  have := neq p e
  simp only [D,ite_eq_right e]
  exact iff_of_false (by omega) (Ne.symm e)

theorem sym (v w : Point p) : D p v w = D p w v := by
  by_cases e : v=w
  · rw [e]
  simp only [D,ite_eq_right e,ite_eq_right (Ne.symm e)]; omega

theorem tri (a b c : Point p) : D p a c ≤ D p a b + D p b c := by
  by_cases ab : a=b
  · subst b; omega
  by_cases bc : b=c
  · subst c; omega
  simp only [D,ite_eq_right ab,ite_eq_right bc]
  split <;> omega

theorem toStem (u : Point p) (x : Nat) (h : x ≤ p.m) :
    D p u (stem p x h) = (u.val.1-x)+(x-u.val.1)+u.val.2 := by
  unfold D
  split
  · next e => rw [e]; simp [stem]
  · simp [stem]

theorem predecessor (a b : Point p) (ne : a ≠ b) :
    ∃ z, D p z b = 1 ∧ D p a z + 1 = D p a b := by
  have f := flag p b
  have := neq p ne
  have ma := a.property.1
  have mb := b.property.1
  by_cases leaf : b.val.2=1
  · refine ⟨stem p b.val.1 mb,?_,?_⟩
    · rw [sym,toStem]; omega
    · rw [toStem, D, ite_eq_right ne]; omega
  by_cases same : a.val.1 = b.val.1
  · have := flag p a
    exact ⟨a,by rw [D,ite_eq_right ne]; omega,by rw [(zero p a a).mpr rfl,D,ite_eq_right ne]; omega⟩
  by_cases lt : a.val.1 < b.val.1
  · refine ⟨stem p (b.val.1-1) (by omega),?_,?_⟩
    · rw [sym,toStem]; omega
    · rw [toStem,D,ite_eq_right ne]; omega
  refine ⟨stem p (b.val.1+1) (by omega),?_,?_⟩
  · rw [sym,toStem]; omega
  · rw [toStem,D,ite_eq_right ne]; omega

theorem cross (P : Point p → Prop) (a : Point p) (ha : P a) (b : Point p)
    (hb : ¬P b) : ∃ x y, P x ∧ ¬P y ∧ D p x y = 1 := by
  have ne : a ≠ b := by intro e; rw [e] at ha; contradiction
  obtain ⟨z,zb,eq⟩ := predecessor p a b ne
  by_cases h : P z
  · exact ⟨z,b,h,hb,zb⟩
  exact cross P a ha z h
termination_by D p a b
decreasing_by omega

def graph : Space (Point p) where
  d := D p
  self := fun x => (zero p x x).mpr rfl
  sym := sym p
  sep := by intro a b e; have : D p a b ≠ 0 := fun h => e ((zero p a b).mp h).symm; omega
  tri := tri p
  cut := by rintro P ⟨a,ha⟩ ⟨b,hb⟩; exact cross p P a ha b hb
  neighbor := by
    intro b
    have := p.size
    by_cases h : b.val.1=0
    · obtain ⟨z,zb,_⟩ := predecessor p (stem p 1 (by omega)) b
        (by intro e; rw [← e] at h; simp [stem] at h)
      exact ⟨z,(sym p _ _).trans zb⟩
    obtain ⟨z,zb,_⟩ := predecessor p (stem p 0 (by omega)) b
      (by intro e; rw [← e] at h; simp [stem] at h)
    exact ⟨z,(sym p _ _).trans zb⟩

theorem geo : Shortest (graph p) := by
  constructor
  · exact zero p
  intro a b k
  constructor
  · intro h
    by_cases e : a=b
    · subst b; exact ⟨a,by rw [Space.self]; omega,by unfold Near; rw [Space.self]; omega⟩
    obtain ⟨z,zb,eq⟩ := predecessor p a b e
    change D p a b ≤ k+1 at h
    exact ⟨z, show D p a z ≤ k by omega, Nat.le_of_eq zb⟩
  rintro ⟨z,az,zb⟩
  unfold Near at zb
  have := (graph p).tri a z b
  omega

theorem tree : Tree (graph p) := by
  refine ⟨fun u => 2*u.val.1+u.val.2, ?_, ?_⟩
  · intro a b h
    change D p a b = 1 at h
    have := flag p a
    have := flag p b
    dsimp only
    unfold D at h; split at h <;> omega
  intro x a b ax bx ra rb
  change D p a x = 1 at ax
  change D p b x = 1 at bx
  have := flag p a
  have := flag p b
  have := flag p x
  dsimp only at ra rb
  apply Subtype.ext; apply Prod.ext
  all_goals
    unfold D at ax bx
    split at ax <;> split at bx <;> omega

end Comb
end Cooling63
