import R006Metric
namespace Four
theorem diam {r : Nat} {x y} (h : valid r x) (k : valid r y) :
    d x y ≤ 4*r+3 ∧ (4*r+3 ≤ d x y → gap x.1 y.1 = 1) := by
  have := small x.1 y.1
  unfold valid at *
  unfold d
  repeat' first | omega | split

theorem finite (r : Nat) : ∃ l : List V, ∀ x, valid r x ↔ x ∈ l := by
  refine ⟨(List.finRange 4).flatMap (fun i => (List.range (2*r+2)).map (fun n => (i,n))),?_⟩
  rintro ⟨i,n⟩
  simp [valid];omega

theorem walkStart {r x y n} (w : Walk r x y n) : valid r x := by
  cases w <;> assumption

structure Ret (r : Nat) {X : Type} (E : X → X → Prop) where
  incl : X → V
  proj : V → X
  bounded : ∀ x, valid r (incl x)
  fixed : ∀ x, proj (incl x) = x
  edges : ∀ x y, E x y → step (incl x) (incl y)
  weak : ∀ x y, valid r x → valid r y → step x y → E (proj x) (proj y) ∨ proj x = proj y

-- A distance lower bound on the target, given by an integer potential.
def Far {X : Type} (E : X → X → Prop) (x y : X) (n : Nat) :=
  ∃ f : X → Nat, (∀ a b, E a b → f a ≤ f b + 1) ∧ n + f y ≤ f x

theorem transport {X : Type} {E : X → X → Prop} {r : Nat} (R : Ret r E)
    (x y : X) (n : Nat) (h : Far E x y n) : n ≤ d (R.incl x) (R.incl y) := by
  obtain ⟨f,hf,lowerBound⟩ := h
  have aux {a b k} (w : Walk r a b k) : f (R.proj a) ≤ f (R.proj b) + k := by
    induction w with
    | nil => simp
    | @cons u v z k hu e w ih =>
      rcases R.weak u v hu (walkStart w) e with he|he
      · have := hf _ _ he; omega
      · rw [he]; omega
  have := aux (shortest (R.incl x) (R.incl y) (R.bounded _) (R.bounded _))
  simp only [R.fixed] at this
  omega


structure Arms {X : Type} (E : X → X → Prop) (gap len : Nat) where
  leaf : Fin 3 → X
  height : Fin 3 → X → Nat
  tag : Fin 3 → X → Nat
  long : ∀ i, height i (leaf i) ≥ len
  disjoint : ∀ i j, i ≠ j → ∀ x, height i x = 0 ∨ height j x = 0
  mark : ∀ i x, 0 < height i x → tag i x = gap
  other : ∀ i j, i ≠ j → ∀ x, 0 < height j x → tag i x = 0
  unit : ∀ i x y, E x y → height i x ≤ height i y + 1 ∧ height i y ≤ height i x + 1
  separate : ∀ i j, i ≠ j → ∀ x y, E x y → height i x = 0 ∨ height j y = 0
  centre : ∀ i x y, E x y → tag i x ≤ tag i y + 1
  change : ∀ i j x y, E x y → tag i x ≠ tag i y → height j x = 0 ∧ height j y = 0

theorem armsFar {X : Type} {E : X → X → Prop} {g l : Nat}
    (A : Arms E g l) (hl : 0 < l) (i j : Fin 3) (ne : i ≠ j) :
    Far E (A.leaf i) (A.leaf j) (l+l+g) := by
  refine ⟨fun x => A.height i x + A.tag i x + (l - A.height j x), ?_, ?_⟩
  · intro a b h
    dsimp only
    have hi := A.unit i a b h
    have hj := A.unit j a b h
    have hs := A.separate i j ne a b h
    have hc := A.centre i a b h
    by_cases ht : A.tag i a = A.tag i b
    · omega
    · have := A.change i i a b h ht
      have := A.change i j a b h ht
      omega
  · dsimp only
    have ha := A.long i
    have hb := A.long j
    have := A.disjoint i j ne (A.leaf i)
    have := A.disjoint i j ne (A.leaf j)
    have := A.mark i (A.leaf i) (by omega)
    have := A.other i j ne (A.leaf j) (by omega)
    omega


-- Core can have any cardinality. Each ray starts at root i in the core.
inductive Node (C : Type) (len : Fin 3 → Nat) where
  | hub : C → Node C len
  | ray : (i : Fin 3) → Fin (len i) → Node C len
variable {C : Type} {len : Fin 3 → Nat}
def edge (root : Fin 3 → C) : Node C len → Node C len → Prop
  | .hub _, .hub _ => True
  | .hub x, .ray i j => x = root i ∧ j.val = 0
  | .ray i j, .hub x => x = root i ∧ j.val = 0
  | .ray i j, .ray a b => i = a ∧ j.val ≤ b.val + 1 ∧ b.val ≤ j.val + 1

def depth (i : Fin 3) : Node C len → Nat
  | .hub _ => 0
  | .ray a b => if i = a then b.val+1 else 0
def anchor (root : Fin 3 → C) : Node C len → C
  | .hub x => x
  | .ray a _ => root a

open Classical in
noncomputable def shape (root : Fin 3 → C) (g L : Nat) (small : g ≤ 1)
    (distinct : g = 1 → ∀ i j, i ≠ j → root i ≠ root j)
    (pos : 0 < L) (hl : ∀ i, L ≤ len i) :
    Arms (edge (len:=len) root) g L where
  leaf i := .ray i ⟨L-1,by have := hl i; omega⟩
  height := depth
  tag i x := if root i = anchor root x then g else 0
  long i := by simp [depth]; omega
  disjoint i j ne x := by
    cases x with
    | hub => simp [depth]
    | ray a b =>
      by_cases h : i = a
      · subst a; simp [depth,Ne.symm ne]
      · simp [depth,h]
  mark i x := by
    cases x with
    | hub => simp [depth]
    | ray a b =>
      by_cases h : i = a
      · subst a; simp [anchor]
      · simp [depth,h]
  other i j ne x := by
    cases x with
    | hub => simp [depth]
    | ray a b =>
      by_cases h : j = a
      · subst a
        rcases (show g = 0 ∨ g = 1 by omega) with hg|hg
        · simp [hg]
        · simp [anchor,distinct hg i j ne]
      · simp [depth,h]
  unit i x y := by
    cases x <;> cases y <;> simp only [edge,depth] <;> intro h
    · omega
    · split <;> omega
    · split <;> omega
    · obtain ⟨rfl,_,_⟩ := h
      split <;> omega
  separate i j ne x y := by
    cases x <;> cases y <;> simp only [edge,depth] <;> intro h
    · exact Or.inl trivial
    · exact Or.inl trivial
    · exact Or.inr trivial
    · obtain ⟨rfl,_,_⟩ := h
      split <;> split <;> omega
  centre i x y _ := by split <;> split <;> omega
  change i j x y h := by
    cases x <;> cases y <;> simp only [edge] at h <;> simp only [anchor,depth]
    · simp
    · simp [h.1]; intro bad; exact False.elim (bad rfl)
    · simp [h.1]; intro bad; exact False.elim (bad rfl)
    · simp [h.1]; intro bad; exact False.elim (bad rfl)



theorem noTripod {r : Nat} (l : Fin 3 → Nat) (hl : ∀ i, 2*(r+1) ≤ l i)
    (R : Ret r (edge (len:=l) (fun _ => ()))) : False := by
  let A := shape (len:=l) (fun _ => ()) 0 (2*(r+1)) (by decide) (by intro h; contradiction) (by omega) hl
  have e := transport R _ _ _ (armsFar A (by omega) 0 1 (by decide))
  have b := (diam (R.bounded (A.leaf 0)) (R.bounded (A.leaf 1))).1
  omega

theorem noCliqueTripod {r : Nat} (root : Fin 3 → C)
    (inj : ∀ i j, i ≠ j → root i ≠ root j) (hl : ∀ i, 2*(r+1)-1 ≤ len i)
    (R : Ret r (edge (len:=len) root)) : False := by
  let A := shape root 1 (2*(r+1)-1) (by decide) (fun _ => inj) (by omega) hl
  have f (i j : Fin 3) (ne : i ≠ j) : gap (R.incl (A.leaf i)).1 (R.incl (A.leaf j)).1 = 1 := by
    apply (diam (R.bounded _) (R.bounded _)).2
    have e := transport R _ _ _ (armsFar A (by omega) i j ne)
    omega
  have e := unique _ _ _ (f 0 1 (by decide)) (f 0 2 (by decide))
  have a := f 1 2 (by decide)
  omega

theorem refutation (r : Nat) (hr : 0 < r) :
    (∃ l : List V, ∀ x, valid r x ↔ x ∈ l) ∧ Chordal r ∧
    (∀ x y, valid r x → valid r y → (Walk r x y (d x y) ∧ ∀ n, Walk r x y n → d x y ≤ n)) ∧
    (Wins r (r+1) ∧ ∀ s, s < r+1 → ¬Wins r s) ∧
    (∀ l : Fin 3 → Nat, (∀ i, 2*(r+1) ≤ l i) →
      Ret r (edge (len:=l) (fun _ => ())) → False) ∧
    (∀ (K : Type) (l : Fin 3 → Nat) (root : Fin 3 → K),
      (∀ i j, i ≠ j → root i ≠ root j) → (∀ i, 2*(r+1)-1 ≤ l i) →
        Ret r (edge (len:=l) root) → False) :=
  ⟨finite r,chordal r,fun _ _ u v => ⟨shortest _ _ u v,fun _ => minimal⟩,
    radius hr,noTripod,fun _ _ => noCliqueTripod⟩

#print axioms Four.refutation
end Four
