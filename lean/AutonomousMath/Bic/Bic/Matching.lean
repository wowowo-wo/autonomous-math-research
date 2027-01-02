import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm

/-! # Matching deficits for higher rank hyperbolicity -/
noncomputable section
open Finset
namespace Bic.Rank
abbrev Label (k : ℕ) := Fin k × Bool

def flip (k : ℕ) : Equiv.Perm (Label k) where
  toFun a := (a.1, !a.2)
  invFun a := (a.1, !a.2)
  left_inv a := by simp
  right_inv a := by simp

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} {δ : ℝ}

/-- The Jørgensen–Lang permutation inequality with k antipodal pairs (rank k−1). -/
def JL (X : Type*) [PseudoMetricSpace X] (k : ℕ) (δ : ℝ) : Prop :=
  ∀ x : Label k → X, ∃ π : Equiv.Perm (Label k), π ≠ flip k ∧
    ∑ a, dist (x a) (x (flip k a)) ≤ ∑ a, dist (x a) (x (π a)) + 2*δ

theorem forbid (h : JL X k δ) (x : Label k → X) (w : Label k → ℝ)
    (he : ∀ a, dist (x a) (x (flip k a)) = w a + w (flip k a))
    (hm : ∀ a b, b ≠ flip k a → dist (x a) (x b) + 2*δ < w a + w b)
    (hd : 0 ≤ δ) : False := by
  obtain ⟨π, hn, hp⟩ := h x
  have ha : ∃ a, π a ≠ flip k a := by
    by_contra! hv
    exact hn (Equiv.ext hv)
  obtain ⟨a, ha⟩ := ha
  let g := fun b => w b + w (π b) - dist (x b) (x (π b))
  have hpos (b) : 0 ≤ g b := by
    dsimp [g]
    by_cases hh : π b = flip k b
    · rw [hh, he]; exact sub_nonneg.mpr le_rfl
    · linarith [hm b (π b) hh]
  have ht : 2*δ < ∑ b, g b := by
    apply lt_of_lt_of_le _ (single_le_sum (f := g) (fun i _ => hpos i) (mem_univ a))
    dsimp [g]; linarith [hm a (π a) ha]
  simp only [g, sum_sub_distrib, sum_add_distrib, Equiv.sum_comp] at ht
  simp only [he, sum_add_distrib, Equiv.sum_comp] at hp
  linarith


theorem forbid_pairs (h : JL X k δ) (hd : 0 ≤ δ)
    (a b : Fin k → X) (w v : Fin k → ℝ)
    (he : ∀ i, dist (a i) (b i) = w i + v i)
    (hx : ∀ i j, i ≠ j → dist (a i) (b j) + 2*δ < w i + v j)
    (ha : ∀ i j, dist (a i) (a j) + 2*δ < w i + w j)
    (hb : ∀ i j, dist (b i) (b j) + 2*δ < v i + v j) : False := by
  refine forbid h (fun i => if i.2 then a i.1 else b i.1)
    (fun i => if i.2 then w i.1 else v i.1) ?_ ?_ hd
  · rintro ⟨i, _|_⟩ <;> simp [flip, he, dist_comm (b i) (a i), add_comm]
  · rintro ⟨i, _|_⟩ ⟨j, _|_⟩ hne <;> simp [flip] at hne ⊢
    · exact hb i j
    · rw [dist_comm, add_comm (v i)]
      exact hx j i hne
    · exact hx i j (Ne.symm hne)
    · exact ha i j

def three {α : Type*} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

lemma same_side {o : X} {a : Fin 3 → X} {w : Fin 3 → ℝ}
    (h : ∀ i, dist (a i) o + δ < w i) :
    ∀ i j, dist (a i) (a j) + 2*δ < w i + w j := by
  intro i j
  linarith [h i, h j, dist_triangle_right (a i) (a j) o]

end Bic.Rank
