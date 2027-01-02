import Bic.Trigger

/-! # The first successful dyadic test and the preceding failure -/
noncomputable section
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X}
    {L D ε ρ κ p d w r : ℝ}

lemma Regime.scale_bound (H : Regime L D ε ρ κ)
    (ht : ¬ Trigger a b L D ε κ p d w (r/2)) : r ≤ D/512 := by
  have hh : κ*(r/2)^2 < 262144*ε := lt_of_not_ge fun h => ht (Or.inl h)
  have hd := H.pos
  have hb : (D*r)^2 < (1024*ρ*L)^2 := by
    have hl := H.len
    linarith only [mul_lt_mul_of_pos_right hh (by positivity : 0 < 4*L^2*D),
      congrArg (fun t : ℝ => t*(D*r^2)) H.bend,
      congrArg (fun t : ℝ => t*L^2) H.grid]
  have hc := lt_of_pow_lt_pow_left₀ 2
    (show 0 ≤ 1024*ρ*L from mul_nonneg (by have := H.mesh; positivity) H.len.le) hb
  apply le_of_mul_le_mul_left _ hd
  linarith only [hc,H.small,mul_pos H.mesh H.len]

namespace Grid
variable {i : Idx}

structure Chosen (a b : ℝ → X) (L D κ ε ρ : ℝ) (i : Idx) (w r : ℝ) : Prop extends
    Sample a b L D κ ε ρ i w where
  active : Trigger a b L D ε κ (tilt D ε i.1) (offset ρ i.2) w r
  inactive : ¬ Trigger a b L D ε κ (tilt D ε i.1) (offset ρ i.2) w (r/2)
  above : 2*ρ ≤ r
  below : r ≤ D/512

theorem Sample.choose_scale (H : Regime L D ε ρ κ) (h : Sample a b L D κ ε ρ i w) :
    ∃ k, Chosen a b L D κ ε ρ i w (step ρ (k+1)) := by
  classical
  have ex := triggered H a b (tilt D ε i.1) (offset ρ i.2) w
  have ht := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by
    intro hz
    rw [hz] at ht
    exact h.first H (by simpa [step] using ht)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk] at ht
  have hl := Nat.find_min ex (show k < Nat.find ex by omega)
  have he : step ρ k = step ρ (k+1)/2 := by rw [step_next]; ring
  rw [he] at hl
  refine ⟨k,h,ht,hl,?_,H.scale_bound hl⟩
  rw [step_next]
  exact mul_le_mul_of_nonneg_left (step_base H.mesh k) (by norm_num)

lemma Chosen.slope {j : Idx} {z : ℝ}
    (h : Chosen a b L D κ ε ρ i w r) (g : Chosen a b L D κ ε ρ j z r)
    (he : i.2 = j.2) (hz : |w-z| ≤ r/4) :
    |tilt D ε i.1 - tilt D ε j.1| * r < 524288*ε := by
  by_contra! hh
  apply h.inactive
  refine Or.inr ⟨tilt D ε j.1,z,?_,by linarith,by linarith⟩
  rw [he]
  exact g.toTouch

end Grid
end Bic.Rank
