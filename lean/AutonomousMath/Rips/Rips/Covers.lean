import Rips.Nets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Rips
open Classical Finset
noncomputable section
variable {X : Type} [Fintype X] [MetricSpace X] {m : ℕ}

def ball (R : ℝ) (x : X) : Finset X := univ.filter fun y => dist y x ≤ R

def active (π : X → X) (R : ℝ) : Finset (Finset X) :=
  univ.biUnion (fun x : X => (((ball R x).image π).powerset).erase ∅)

def nonsing (π : X → X) (R : ℝ) :=
  (active π R).filter fun s => 2 ≤ s.card

def Covers (r : Fin m → ℝ) (D : Finset (X × Fin m)) : Prop :=
  ∀ i : Fin m, ∀ x : X, ∀ A : Finset X, 2 ≤ A.card →
    (∀ y ∈ A, dist y x ≤ r i) →
    ∃ p ∈ D, p.2 ≤ i ∧ ∀ y ∈ A, dist y p.1 ≤ 2 * r p.2

theorem mem_ball {R : ℝ} {x y : X} : y ∈ ball R x ↔ dist y x ≤ R := by
  simp [ball]

theorem mem_active {π : X → X} {R : ℝ} {s : Finset X} :
    s ∈ active π R ↔ s.Nonempty ∧ ∃ x, s ⊆ (ball R x).image π := by
  simp only [active,mem_biUnion,mem_univ,true_and,mem_erase,mem_powerset,nonempty_iff_ne_empty]
  exact ⟨fun ⟨x,h,hx⟩ => ⟨h,x,hx⟩,fun ⟨h,x,hx⟩ => ⟨x,h,hx⟩⟩

private theorem cost_pow (n : ℕ) (h : 2 ≤ n) : (5:ℝ)^n ≤ 8^n - 8 := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ,pow_succ]
    linarith [show (0:ℝ) ≤ 5^n by positivity]

omit [Fintype X] [MetricSpace X] in
private theorem cost_subsets (B : Finset X) (h : B.Nonempty)
    (F : Finset (Finset X)) (hf : ∀ s ∈ F, 2 ≤ s.card) :
    (∑ s ∈ F.filter (fun s => s ⊆ B), (4:ℝ)^s.card) ≤ 8^B.card - 8 := by
  by_cases hb : 2 ≤ B.card
  · apply le_trans _ (cost_pow B.card hb)
    have eq := prod_one_add (f := fun _ : X => (4:ℝ)) B
    simp only [prod_const] at eq
    norm_num at eq
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg
      (fun s hs => mem_powerset.mpr (mem_filter.mp hs).2) (fun _ _ _ => by positivity)
  have hc : B.card = 1 := by have := card_pos.mpr h; omega
  have empty : F.filter (fun s => s ⊆ B) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨hs,sub⟩ := mem_filter.mp hs
    exact hb ((hf s hs).trans (card_le_card sub))
  rw [empty,sum_empty,hc,pow_one,sub_self]

theorem nonsing_le {r : Fin m → ℝ} {D : Finset (X × Fin m)}
    (pos : ∀ i, 0 < r i) (cov : Covers r D) (π : X → X) (i : Fin m) :
    (∑ s ∈ nonsing π (r i), (4:ℝ)^s.card) ≤
      ∑ p ∈ D.filter (fun p => p.2 ≤ i), ((8:ℝ)^((ball (2*r p.2) p.1).image π).card - 8) := by
  let F := nonsing π (r i)
  let E := D.filter (fun p => p.2 ≤ i)
  let B := fun p : X × Fin m => (ball (2*r p.2) p.1).image π
  have hf : ∀ s ∈ F, 2 ≤ s.card := fun _ hs => (mem_filter.mp hs).2
  have cover (s : Finset X) (hs : s ∈ F) : ∃ p ∈ E, s ⊆ B p := by
    obtain ⟨x,hx⟩ := (mem_active.mp (mem_filter.mp hs).1).2
    obtain ⟨p,hp,hi,sub⟩ := cov i x (ball (r i) x)
      ((hf s hs).trans ((card_le_card hx).trans card_image_le)) (fun _ hy => mem_ball.mp hy)
    exact ⟨p,mem_filter.mpr ⟨hp,hi⟩,hx.trans (image_subset_image
      (fun y hy => mem_ball.mpr (sub y hy)))⟩
  calc
    _ ≤ ∑ s ∈ F, ∑ p ∈ E, if s ⊆ B p then (4:ℝ)^s.card else 0 := by
      apply sum_le_sum
      intro s hs
      obtain ⟨p,hp,hsub⟩ := cover s hs
      rw [← sum_filter]
      exact single_le_sum (f := fun _ => (4:ℝ)^s.card) (fun _ _ => by positivity)
        (mem_filter.mpr ⟨hp,hsub⟩)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      rw [← sum_filter]
      have h : (B p).Nonempty := ⟨π p.1,mem_image.mpr ⟨p.1,mem_ball.mpr (by
        rw [dist_self]; linarith [pos p.2]),rfl⟩⟩
      exact cost_subsets (B p) h F hf

end
end Rips
