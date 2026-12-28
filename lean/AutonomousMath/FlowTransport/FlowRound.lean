import FlowAssemble

/-!
# Rational capacities

We round upward by a prescribed relative amount, retaining every label
and endpoint. A second use of metric duality controls the quality loss.
This is an existence result. It gives no bound on bit complexity.
-/

namespace FlowLift
open Finset

variable {A V E W D : Type}

/-- Zero capacities stay zero, including any unused edge slots. -/
theorem Graph.round_up (H : Graph A W D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (H' : Graph A W D) (q : D → ℚ), H'.label = H.label ∧ H'.src = H.src ∧
      H'.dst = H.dst ∧ (∀ e, H'.cap e = (q e : ℝ)) ∧
      ∀ e, H.cap e ≤ H'.cap e ∧ H'.cap e ≤ (1 + δ) * H.cap e := by
  have h (e : D) : ∃ t : ℚ, H.cap e ≤ (t : ℝ) ∧ (t : ℝ) ≤ (1 + δ) * H.cap e := by
    rcases (H.nn e).eq_or_lt with hz | hp
    · exact ⟨0,by simp [← hz]⟩
    have hu : H.cap e < (1 + δ) * H.cap e := by
      rw [add_mul, one_mul]
      exact lt_add_of_pos_right _ (mul_pos hδ hp)
    obtain ⟨t,hl,hr⟩ := exists_rat_btwn hu
    exact ⟨t,hl.le,hr.le⟩
  choose q hq using h
  let H' : Graph A W D :=
    { H with cap := fun e => (q e : ℝ), nn := fun e => (H.nn e).trans (hq e).1 }
  exact ⟨H',q,rfl,rfl,rfl,fun _ => rfl,hq⟩

variable [Fintype D]

theorem Graph.cost_round {H H' : Graph A W D} {δ : ℝ}
    (hs : H'.src = H.src) (ht : H'.dst = H.dst)
    (hcap : ∀ e, H.cap e ≤ H'.cap e ∧ H'.cap e ≤ (1 + δ) * H.cap e) (r : PM W) :
    cost H r ≤ cost H' r ∧ cost H' r ≤ (1 + δ) * cost H r := by
  unfold cost
  rw [hs,ht,mul_sum]
  constructor
  · exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hcap e).1 (r.nn _ _)
  · refine sum_le_sum fun e _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcap e).2 (r.nn _ _)

variable [Fintype A] [Fintype E] [DecidableEq E] [DecidableEq D]
variable {G : Graph A V E} {H H' : Graph A W D} {ε : ℝ}

/-- The two quality factors multiply. Both can be chosen as one plus
one third of the final tolerance when that tolerance is at most one. -/
theorem Quality.of_round (hQ : Quality G H (ε / 3)) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (hl : H'.label = H.label) (hs : H'.src = H.src) (ht : H'.dst = H.dst)
    (hcap : ∀ e, H.cap e ≤ H'.cap e ∧ H'.cap e ≤ (1 + ε / 3) * H.cap e) :
    Quality G H' ε := by
  have hp : 0 < 1 + ε / 3 := by linarith
  have hc := Graph.cost_round hs ht hcap
  refine ⟨hl.symm ▸ hQ.1,?_⟩
  intro y hy
  have hb (r : PM W) : bill H' y r = bill H y r := by simp only [bill,hl]
  constructor
  · intro h
    have hp' := passes_of_routes H y ((hQ.2 y hy).1 h)
    exact routes_of_passes H' y hy fun r => (hb r).trans_le ((hp' r).trans (hc r).1)
  intro h
  have hp' := passes_of_routes H' y h
  have hpass : passes H (fun a b => (1 + ε / 3)⁻¹ * y a b) := by
    intro r
    rw [bill_scale, inv_mul_le_iff₀ hp, ← hb]
    exact (hp' r).trans (hc r).2
  have hy' (a b : A) := mul_nonneg (inv_nonneg.mpr hp.le) (hy a b)
  have hback := passes_of_routes G _ ((hQ.2 _ hy').2 (routes_of_passes H _ hy' hpass))
  have hpos : 0 < 1 + ε := by linarith
  apply routes_of_passes G _ (fun a b => mul_nonneg (inv_nonneg.mpr hpos.le) (hy a b))
  intro r
  have h' := hback r
  rw [bill_scale, inv_mul_le_iff₀ hp, bill_scale, inv_mul_le_iff₀ hp, ← mul_assoc] at h'
  rw [bill_scale, inv_mul_le_iff₀ hpos]
  exact h'.trans (mul_le_mul_of_nonneg_right (by nlinarith) (cost_nn G r))

/-- Rational output is possible on the very same vertex and edge types,
even if the input graph has real capacities. -/
theorem Quality.rationalize (hQ : Quality G H (ε / 3)) (hε : 0 < ε) (h₁ : ε ≤ 1) :
    ∃ H' : Graph A W D, Quality G H' ε ∧ ∃ q : D → ℚ, ∀ e, H'.cap e = (q e : ℝ) := by
  obtain ⟨H',q,hl,hs,ht,hq,hcap⟩ := H.round_up (show 0 < ε / 3 by linarith)
  exact ⟨H',hQ.of_round hε h₁ hl hs ht hcap,q,hq⟩

end FlowLift

#print axioms FlowLift.Graph.round_up
#print axioms FlowLift.Quality.of_round
#print axioms FlowLift.Quality.rationalize
