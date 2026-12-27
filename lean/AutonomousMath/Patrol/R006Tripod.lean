import R006Patrol
namespace Patrol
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

theorem noTripod (l : Fin 3 → Nat) (hl : ∀ i, 4 ≤ l i)
    (R : Ret (edge (len:=l) (fun _ => ()))) : False :=
  (counterexample.2.2.2 _ _ R).1
    (shape _ 0 4 (by decide) (by intro h; contradiction) (by decide) hl)
theorem noCliqueTripod (root : Fin 3 → C)
    (inj : ∀ i j, i ≠ j → root i ≠ root j) (hl : ∀ i, 3 ≤ len i)
    (R : Ret (edge (len:=len) root)) : False :=
  (counterexample.2.2.2 _ _ R).2
    (shape root 1 3 (by decide) (fun _ => inj) (by decide) hl)
#print axioms noTripod
#print axioms noCliqueTripod

theorem refutation :
    Chordal ∧ (∀ x y, ∃ n, Walk step x y n) ∧
    (Wins 2 ∧ ∀ r, r < 2 → ¬ Wins r) ∧
    (∀ l : Fin 3 → Nat, (∀ i, 4 ≤ l i) → Ret (edge (len:=l) (fun _ => ())) → False) ∧
    (∀ (K : Type) (l : Fin 3 → Nat) (root : Fin 3 → K),
      (∀ i j, i ≠ j → root i ≠ root j) → (∀ i, 3 ≤ l i) →
        Ret (edge (len:=l) root) → False) :=
  ⟨chordal, counterexample.2.1, radius, noTripod, fun _ _ => noCliqueTripod⟩
#print axioms refutation
end Patrol
