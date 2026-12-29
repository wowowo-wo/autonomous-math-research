import Recover.ModelGraph

/-! # Paths in finite networks

An undirected path may repeat an edge. Shortening it to a trail can only
decrease length. We first work with convenient auxiliary vertex names,
then embed them in the slots used by the linear model family.
-/

namespace Recover
open Finset
open scoped Classical

variable {X V : Type} {k : ℕ} {g : Fin k → V × V}
variable {x y z : V} {E F : Finset (Fin k)}

namespace Trail

private theorem suffix (p : Trail g x y E) (i : Fin k) (hi : i ∈ E)
    (hz : (g i).1 = z ∨ (g i).2 = z) : ∃ H ⊆ E, Trail g z y H := by
  induction p with
  | nil _ => simp at hi
  | @step a b c S j adj hj rest ih =>
    rcases mem_insert.mp hi with rfl | hi
    · have side : a = z ∨ b = z := by
        rcases adj with h | h
        · simpa only [h] using hz
        · simpa only [h] using hz.symm
      rcases side with rfl | rfl
      · exact ⟨_, Subset.rfl, .step i adj hj rest⟩
      · exact ⟨_, subset_insert _ _, rest⟩
    · obtain ⟨H, sub, h⟩ := ih hi
      exact ⟨H, sub.trans (subset_insert _ _), h⟩

/-- Concatenate and shortcut repeats. -/
theorem join (p : Trail g x y E) (q : Trail g y z F) :
    ∃ H ⊆ E ∪ F, Trail g x z H := by
  induction p with
  | nil _ => exact ⟨F, subset_union_right, q⟩
  | @step a b c S i adj _ _ ih =>
    obtain ⟨H, sub, h⟩ := ih q
    rw [insert_union]
    by_cases hi : i ∈ H
    · have ha : (g i).1 = a ∨ (g i).2 = a := by
        rcases adj with e | e <;> simp [e]
      obtain ⟨J, sub', path⟩ := h.suffix i hi ha
      exact ⟨J, sub'.trans (sub.trans (subset_insert _ _)), path⟩
    · exact ⟨_, insert_subset_insert _ sub, .step i adj hi h⟩

theorem reverse (p : Trail g x y E) : ∃ H ⊆ E, Trail g y x H := by
  induction p with
  | nil _ => exact ⟨_, Subset.rfl, .nil _⟩
  | @step a b c S i adj _ _ ih =>
    obtain ⟨H, sub, h⟩ := ih
    have back : Trail g b a {i} := .step i adj.symm (by simp) (.nil _)
    obtain ⟨J, sj, path⟩ := h.join back
    refine ⟨J, sj.trans ?_, path⟩
    exact union_subset (sub.trans (subset_insert _ _))
      (singleton_subset_iff.mpr (mem_insert_self _ _))

end Trail

namespace Network
variable {w : Fin k → ℝ} {r s : ℝ}

def Reaches (g : Fin k → V × V) (w : Fin k → ℝ) (x y : V) (r : ℝ) : Prop :=
  ∃ E, Trail g x y E ∧ (∑ i ∈ E, w i) ≤ r

theorem Reaches.flip (p : Reaches g w x y r) (hw : ∀ i, 0 < w i) :
    Reaches g w y x r := by
  obtain ⟨E, trail, le⟩ := p
  obtain ⟨F, sub, q⟩ := trail.reverse
  exact ⟨F, q, (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => (hw i).le).trans le⟩

theorem Reaches.trans (p : Reaches g w x y r) (q : Reaches g w y z s)
    (hw : ∀ i, 0 < w i) : Reaches g w x z (r + s) := by
  obtain ⟨E, left, le⟩ := p
  obtain ⟨F, right, le'⟩ := q
  obtain ⟨H, sub, path⟩ := left.join right
  refine ⟨H, path, ?_⟩
  calc
    _ ≤ ∑ i ∈ E ∪ F, w i := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => (hw i).le
    _ ≤ (∑ i ∈ E ∪ F, w i) + ∑ i ∈ E ∩ F, w i :=
      le_add_of_nonneg_right (sum_nonneg fun i _ => (hw i).le)
    _ = (∑ i ∈ E, w i) + ∑ i ∈ F, w i := sum_union_inter
    _ ≤ _ := add_le_add le le'

end Network

/-- If there are at most k auxiliary vertices, no connectivity test
is needed for auxiliary vertices that are never used in a route. -/
theorem Realized.of_aux {C : Type} [Fintype C] [Nonempty X] {d : Table X}
    (size : Fintype.card C ≤ k) (g : Fin k → (X ⊕ C) × (X ⊕ C)) (w : Fin k → ℝ)
    (hw : ∀ i, 0 < w i)
    (att : ∀ x y, Network.Reaches g w (.inl x) (.inl y) (d x y))
    (opt : ∀ x y E, Trail g (.inl x) (.inl y) E → d x y ≤ ∑ i ∈ E, w i) :
    Realized d k := by
  have bound : Fintype.card C ≤ Fintype.card (Fin k) := by simpa
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le bound
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let f : X ⊕ C → X ⊕ Fin k := Sum.map id u
  let t : Fin k → X ⊕ C := Function.extend u Sum.inr fun _ => Sum.inl x₀
  let r : X ⊕ Fin k → X ⊕ C := Sum.elim Sum.inl t
  have inv : ∀ z, r (f z) = z := by
    rintro (x | c)
    · rfl
    · exact u.injective.extend_apply Sum.inr (fun _ => Sum.inl x₀) c
  let G : Host X k := fun i => (f (g i).1, f (g i).2)
  have back (i) : g i = (r (G i).1, r (G i).2) := by simp [G, inv]
  refine ⟨G, w, hw, ?_⟩
  intro x y
  constructor
  · obtain ⟨E, p, le⟩ := att x y
    exact ⟨E, p.map f (G := G) (fun _ => rfl), le_antisymm (opt x y E p) le⟩
  · intro E p
    exact opt x y E (p.map r back)

end Recover
