import Rips.Choice

namespace Rips
open Finset Classical
noncomputable section
variable {X : Type} [MetricSpace X] (P : Finset X) [Nonempty P]
  (L Q : ℕ) (R r : ℝ)

theorem prob_nn (hl : 1 ≤ L) (hR : 0 < R) (hr : 0 < r) : 0 ≤ prob L R r := by
  have : 0 < (L:ℝ) := by exact_mod_cast hl
  unfold prob
  positivity

theorem local_bound (hl : 1 ≤ L) (hq : 1 ≤ Q) (hn : 4*P.card ≤ 2^Q)
    (hr : 0 < r) (ht : r ≤ R)
    (x : X) (U : Finset X) (hu : ∀ y ∈ U, dist y x ≤ 2*r)
    (z b : ℝ) (hz : 1 ≤ z) (hpz : prob L R r*z < 1)
    (hb : transform (prob L R r) z ≤ b) :
    let S := box P (4096*L*Q)
    let w := weight (X := P) (4096*L)
    (∑ a ∈ S, w a * z^((U ∩ P).image (assign P L R a)).card) ≤
      b^(if (U ∩ P).Nonempty then (1:ℕ) else 0) * ∑ a ∈ S, w a := by
  intro S w
  split
  · rw [pow_one]
    have hR := hr.trans_le ht
    obtain ⟨hm,he⟩ := width_bound hl hr ht
    have t := pivot_tail (bias P L R x) _ _ Q hm hq (by simpa using hn)
      _ (prob_nn L R r hl hR hr) he
    have m := moment S w (fun _ _ => weight_nonneg _ _)
      (fun a => (near (score (bias P L R x) a) (width L R r)).card)
      _ z (prob_nn L R r hl hR hr) hz hpz t
    apply le_trans _ (m.trans (mul_le_mul_of_nonneg_right hb
      (sum_nonneg fun _ _ => weight_nonneg _ _)))
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz
      (assign_card P L R a hR x r U hu)) (weight_nonneg _ _)
  rename_i h
  simp [not_nonempty_iff_eq_empty.mp h]

end
end Rips
