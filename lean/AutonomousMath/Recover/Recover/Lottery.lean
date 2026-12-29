import Recover.Game

/-! # Paying the cost of an expensive test by sampling it -/
namespace Recover
open Finset
open scoped Classical
variable {X : Type} {S : Domain X} {P : Goal X} {b : Bill X}

theorem Plan.lottery {I : Type} (s : Finset I) (ne : s.Nonempty)
    (a : ℝ) (g : I → Bill X) (save : Bill X)
    (plans : ∀ i ∈ s, Plan P S (fun d => b d + a - g i d))
    (pay : ∀ d ∈ S, s.card * save d ≤ ∑ i ∈ s, g i d) :
    Plan P S (fun d => b d + a - save d) := by
  refine .uniform s ne (fun i d => b d + a - g i d) plans ?_
  intro d h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub]
  exact sub_le_sub_left (pay d h) _

theorem Plan.thin (m : ℕ) (hm : 0 < m) (g : Bill X)
    (test : Plan P S (fun d => b d + 1 + 2*m - m*g d))
    (skip : Plan P S (fun d => b d + 1)) :
    Plan P S (fun d => b d + 3 - g d) := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have t : 0 < (m:ℝ) := by positivity
  refine .coin (1/m) (by positivity) (by rw [div_le_iff₀ t,one_mul]; exact h) test skip ?_
  intro d _
  apply le_of_eq
  field_simp
  ring

theorem Plan.triple (u v w : Bill X)
    (l : Plan P S (fun d => b d + 3 - u d))
    (m : Plan P S (fun d => b d + 3 - v d))
    (r : Plan P S (fun d => b d + 3 - w d))
    (gain : ∀ d ∈ S, 9 ≤ u d + v d + w d) :
    Plan P S b := by
  have q : Plan P S (fun d => b d + 3 - (v d + w d)/2) :=
    .coin (1/2) (by norm_num) (by norm_num) m r (by intros; linarith)
  exact .coin (1/3) (by norm_num) (by norm_num) l q (by
    intro d h
    linarith [gain d h])

noncomputable def reward (a : ℝ) (R : Prop) : ℝ := if R then a else 0

theorem reward_nn {a : ℝ} (h : 0 ≤ a) (R : Prop) : 0 ≤ reward a R := by
  unfold reward
  split <;> trivial

theorem reward_sum {I : Type} (s : Finset I) (R : I → Prop) (a : ℝ) :
    ∑ i ∈ s, reward a (R i) = (s.filter R).card * a := by
  simp [reward, ← Finset.sum_filter]
end Recover
