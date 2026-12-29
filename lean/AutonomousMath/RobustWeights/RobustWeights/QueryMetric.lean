import RobustWeights.Basic

/-! # Equilateral inputs and a hidden short pair -/

namespace RobustWeights.Query
noncomputable section
open Finset
open scoped Classical

variable {X : Type*} {a r : ℝ}

abbrev Table (X : Type*) := X → X → ℝ

def Strict (d : Table X) : Prop := Metric d ∧ ∀ x y, x ≠ y → 0 < d x y

def Ultra (d : Table X) : Prop :=
  Strict d ∧ ∀ x y z, d x z ≤ max (d x y) (d y z)

def flat (a : ℝ) : Table X := fun x y => if x = y then 0 else a

def hidden (a r : ℝ) (P : Finset X) : Table X := fun x y =>
  if x = y then 0 else if x ∈ P ∧ y ∈ P then r else a

theorem ultra_hidden (hr : 0 < r) (hra : r ≤ a) (P : Finset X) :
    Ultra (hidden a r P) := by
  have nn (x y : X) : 0 ≤ hidden a r P x y := by
    unfold hidden
    split_ifs <;> linarith
  have strong (x y z : X) :
      hidden a r P x z ≤ max (hidden a r P x y) (hidden a r P y z) := by
    rw [le_max_iff]
    unfold hidden
    grind
  refine ⟨⟨⟨nn, fun _ => by simp [hidden], ?_, ?_⟩, ?_⟩, strong⟩
  · intro x y
    simp only [hidden, eq_comm (a := x) (b := y), and_comm (a := x ∈ P)]
  · intro x y z
    exact (strong x y z).trans
      (max_le (le_add_of_nonneg_right (nn y z)) (le_add_of_nonneg_left (nn x y)))
  intro x y h
  simp only [hidden, h, ↓reduceIte]
  split <;> linarith

theorem ultra_flat (ha : 0 < a) : Ultra (flat (X := X) a) := by
  have eq : (flat a : Table X) = hidden a a ∅ := by funext x y; simp [hidden, flat]
  rw [eq]
  exact ultra_hidden ha le_rfl _

theorem unchanged {P : Finset X} (hP : P.card = 2) {x y : X} (hne : ({x,y} : Finset X) ≠ P) :
    flat a x y = hidden a r P x y := by
  by_cases h : x = y
  · simp [flat, hidden, h]
  have no : ¬(x ∈ P ∧ y ∈ P) := by
    rintro ⟨hx, hy⟩
    apply hne
    exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by simp [hP, h])
  simp [flat, hidden, no]

/-- A normalized symmetric rule on subconfigurations. We require locality only
when inserting the last label. The radius may depend on the fixed label set. -/
structure Rule (X : Type*) (a : ℝ) where
  w : Table X → Finset X → X → ℝ
  norm : ∀ d, Strict d → ∀ S, S.Nonempty → ∑ x ∈ S, w d S x = 1
  symm : ∀ d, Strict d → ∀ S, ∀ p : Equiv.Perm X, (∀ x, p x ∈ S ↔ x ∈ S) →
    (∀ x ∈ S, ∀ y ∈ S, d (p x) (p y) = d x y) → ∀ x ∈ S, w d S (p x) = w d S x
  locality : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ d, Strict d →
    ∀ S, ∀ i ∈ S, ∀ y ∈ S, ∀ j ∉ S, (∀ x, x ≠ j → x ∈ S) → d i j < δ → a ≤ d i y →
      |w d (insert j S) y - w d S y| ≤ ε

theorem Rule.uniform (W : Rule X a) {d : Table X} (hd : Strict d) {S : Finset X}
    (h : ∀ x ∈ S, ∀ y ∈ S, d x y = flat a x y) {y : X} (hy : y ∈ S) :
    (S.card : ℝ) * W.w d S y = 1 := by
  have eq (x : X) (hx : x ∈ S) : W.w d S x = W.w d S y := by
    let p := Equiv.swap x y
    have perm (z) : p z ∈ S ↔ z ∈ S := by
      unfold p
      rw [Equiv.swap_apply_def]
      split_ifs <;> grind
    have iso (u) (hu : u ∈ S) (v) (hv : v ∈ S) : d (p u) (p v) = d u v := by
      rw [h _ ((perm _).mpr hu) _ ((perm _).mpr hv), h u hu v hv]
      simp [flat]
    simpa [p] using (W.symm d hd S p perm iso x hx).symm
  have norm := W.norm d hd S ⟨y, hy⟩
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul] at norm
  exact norm

end
end RobustWeights.Query
