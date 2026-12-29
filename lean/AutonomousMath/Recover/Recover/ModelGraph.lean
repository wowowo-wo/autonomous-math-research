import Recover.Model

/-! # From arbitrary graph vertices to the finite model family

The names of auxiliary vertices do not enter the index. Every connected
finite graph with k edges fits the padded host, and relabeling preserves
the set of available trail supports between the labels.
-/

namespace Recover
open Finset
open scoped Classical

variable {X V W : Type} {k : ℕ}

/-- Relabeling vertices carries a trail to one with the very same edges. -/
theorem Trail.map {g : Fin k → V × V} {a b E} (p : Trail g a b E)
    (f : V → W) {G : Fin k → W × W} (hf : ∀ i, G i = (f (g i).1, f (g i).2)) :
    Trail G (f a) (f b) E := by
  induction p with
  | nil _ => exact .nil _
  | step i adj hi _ ih =>
    refine .step i ?_ hi ih
    rcases adj with h | h
    · exact .inl (by rw [hf, h])
    · exact .inr (by rw [hf, h])

variable [Nonempty X] [Fintype V]

private theorem slots (lab : X ↪ V) (size : Fintype.card V ≤ k+1) :
    ∃ (f : V → X ⊕ Fin k) (r : X ⊕ Fin k → V),
      Function.LeftInverse r f ∧ ∀ x, f (lab x) = .inl x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let A (v : V) : Prop := ∃ x, lab x = v
  have small : Fintype.card {v // ¬ A v} < Fintype.card V :=
    Fintype.card_subtype_lt (x := lab x₀) (not_not_intro ⟨x₀, rfl⟩)
  have bound : Fintype.card {v // ¬ A v} ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le bound
  let f : V → X ⊕ Fin k :=
    fun v => if h : A v then .inl h.choose else .inr (u ⟨v,h⟩)
  let t : Fin k → V := Function.extend u Subtype.val fun _ => lab x₀
  refine ⟨f, Sum.elim lab t, ?_, ?_⟩
  · intro v
    unfold f
    split
    · rename_i h
      exact h.choose_spec
    · rename_i h
      exact u.injective.extend_apply Subtype.val (fun _ => lab x₀) ⟨v,h⟩
  · intro x
    have hx : A (lab x) := ⟨x, rfl⟩
    rw [show f (lab x) = Sum.inl hx.choose by unfold f; rw [dite_eq_left hx]]
    exact congrArg Sum.inl (lab.injective hx.choose_spec)

/-- An arbitrary connected realization with a distinguished injection
of labels can be used in the model bound without indexing its vertex set. -/
theorem Realized.of_graph {d : Table X} (g : Fin k → V × V) (lab : X ↪ V)
    (conn : ∀ a b, ∃ E, Trail g a b E) (w : Fin k → ℝ) (pos : ∀ i, 0 < w i)
    (att : ∀ x y, ∃ E, Trail g (lab x) (lab y) E ∧ d x y = ∑ i ∈ E, w i)
    (opt : ∀ x y E, Trail g (lab x) (lab y) E → d x y ≤ ∑ i ∈ E, w i) :
    Realized d k := by
  obtain ⟨f, r, inv, label⟩ := slots lab (Trail.card_connected conn)
  let G : Host X k := fun i => (f (g i).1, f (g i).2)
  have back (i) : g i = (r (G i).1, r (G i).2) := by simp [G, inv _]
  refine ⟨G, w, pos, ?_⟩
  intro x y
  constructor
  · obtain ⟨E, p, eq⟩ := att x y
    refine ⟨E, ?_, eq⟩
    rw [← label x, ← label y]
    exact p.map f fun _ => rfl
  · intro E p
    rw [← label x, ← label y] at p
    apply opt x y
    simpa only [inv _] using p.map r back

end Recover
