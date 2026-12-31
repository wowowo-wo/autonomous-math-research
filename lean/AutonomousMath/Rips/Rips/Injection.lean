import Rips.Offsets
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Choose

namespace Rips
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X]

theorem amplify (d : X → ℤ) (k h M B Q : ℕ) (hM : 1 ≤ M) (hB : B*(k+1) ≤ M) :
    (B:ℝ)^h * (∑ a ∈ (box X (M*Q)).filter (fun a => h < (near (score d a) k).card),
      weight M a) ≤ 2^h * ∑ b ∈ box X (M*Q+M), weight M b := by
  let T := (box X (M*Q)).filter fun a => h < (near (score d a) k).card
  have sel (a : X → ℕ) (ha : a ∈ T) := choose_set (score d a) k h (mem_filter.mp ha).2
  choose! S hs sub top using sel
  let P := T.sigma fun a => offsets (S a) B
  let f : (Σ _ : X → ℕ, X → ℕ) → X → ℕ := fun p => promote k p.1 p.2
  have code (p) (hp : p ∈ P) : Code d k h p.1 p.2 (S p.1) := by
    obtain ⟨a,b⟩ := mem_sigma.mp hp
    exact ⟨hs p.1 a,sub p.1 a,top p.1 a,(offsets_mem b).1,(offsets_mem b).2.1⟩
  have inj : Set.InjOn f P := by
    rintro ⟨a,l⟩ hp ⟨b,m⟩ hq e
    obtain ⟨e₁,e₂⟩ := (code _ hp).unique (code _ hq) e
    exact congrArg₂ (fun a l => Sigma.mk a l) e₁ e₂
  have bound (p) (hp : p ∈ P) (x : X) : f p x ≤ p.1 x + M := by
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right _
      ((offsets_mem (mem_sigma.mp hp).2).2.2 x)).trans hB) _
  have sub' : P.image f ⊆ box X (M*Q+M) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    apply Fintype.mem_piFinset.mpr
    intro x
    have h1 : p.1 x < M*Q :=
      mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_sigma.mp hp).1).1 x)
    exact mem_range.mpr ((bound p hp x).trans_lt (Nat.add_lt_add_right h1 M))
  calc
    _ = ∑ p ∈ P, weight M p.1 := by
      unfold P
      rw [sum_sigma,mul_sum]
      refine sum_congr rfl fun a ha => ?_
      simp only [sum_const,nsmul_eq_mul,offsets_card,hs a ha,Nat.cast_pow]
    _ ≤ ∑ p ∈ P, 2^h * weight M (f p) := by
      refine sum_le_sum fun p hp => ?_
      have c := code p hp
      rw [← c.size]
      exact weight_le M hM _ _ _ (bound p hp) (fun x hx => by simp [f,promote,c.zero x hx])
    _ ≤ _ := by
      rw [← mul_sum,← sum_image inj]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub'
        (fun _ _ _ => weight_nonneg M _)) (by positivity)
end
end Rips
