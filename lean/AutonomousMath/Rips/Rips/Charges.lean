import Rips.Cascade
import Rips.Covers
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace Rips
open Finset Classical
noncomputable section

variable {X : Type} [Fintype X] [MetricSpace X] {m L Q : ℕ} {r : Fin m → ℝ}

theorem charges [Nonempty X] (pos : ∀ i, 0 < r i)
    (grow : ∀ i j, i < j → 2*r i ≤ r j) (hl : 1 ≤ L) (hm : m^2 ≤ L)
    (hq : 1 ≤ Q) (hn : 4*Fintype.card X ≤ 2^Q) (D : Finset (X × Fin m)) :
    ∃ f : Fin m → X → X,
      (∀ i x, dist x (f i x) ≤ 4096*Q*r i) ∧
      (∀ i j, i ≤ j → ∀ x y, f i x = f i y → f j x = f j y) ∧
      (∑ i, ∑ p ∈ D.filter (fun p => p.2 ≤ i),
        ((8:ℝ)^((ball (2*r p.2) p.1).image (f i)).card - 8)) ≤ 5*D.card := by
  let T := D.sigma fun p => univ.filter fun i => p.2 ≤ i
  let J := Σ _ : X × Fin m, Fin m
  let U : J → Finset X := fun j => ball (2*r j.1.2) j.1.1
  let g : X → X := fun _ => Classical.arbitrary X
  have valid (j : J) (hj : j ∈ T) : j.1.2 ≤ j.2 ∧ j.2 ∈ (univ : Finset (Fin m)) :=
    ⟨(mem_filter.mp (mem_sigma.mp hj).2).2,mem_univ _⟩
  obtain ⟨f,hf,h⟩ := cascade pos grow hl hm hq hn univ g T U (fun j => j.1.1)
    (fun j => j.1.2) (fun j => j.2) valid (fun _ _ _ hy => mem_ball.mp hy)
  refine ⟨f,fun i => hf.radius i (mem_univ i),fun i j => hf.nested i (mem_univ i) j
    (mem_univ j),?_⟩
  have one (j : J) : ((U j).image g).card = 1 := by
    have ne : (U j).Nonempty := ⟨j.1.1,mem_ball.mpr
      (by rw [dist_self]; linarith [pos j.1.2])⟩
    simp [g,image_const ne]
  simp only [one,pow_one] at h
  have h' := sub_le_sub h (le_refl (∑ _j ∈ T, (8:ℝ)))
  rw [← sum_sub_distrib,← sum_sub_distrib] at h'
  calc
    _ = ∑ j ∈ T, ((8:ℝ)^((U j).image (f j.2)).card - 8) := by
      unfold T
      rw [sum_sigma]
      simp only [sum_filter,U]
      rw [sum_comm]
    _ ≤ _ := by
      apply h'.trans
      unfold T
      rw [sum_sigma,mul_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun p _ => sum_env_le pos grow hl hm p.2
end
end Rips
