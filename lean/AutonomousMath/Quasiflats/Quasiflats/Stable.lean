import Quasiflats.Embedding
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Stable lengths and the converse properness criterion -/


namespace Quasiflats
noncomputable section
open Finset Equiv

open Filter Topology
namespace Action
variable {n : ℕ} {X : Type*} [Nonempty X] (A : Action n X)

theorem proper_iff : A.Proper ↔ ∀ R : ℝ, Set.Finite {v | A.tau v ≤ R} := by
  refine ⟨A.finite_ball,fun h R _ => ⟨(h R).toFinset.card,fun x S e => ?_⟩⟩
  apply card_le_card
  intro v hv
  exact (h R).mem_toFinset.mpr ((A.tau_le v x).trans (e v hv))

theorem stable (x : X) (v : L n) :
    Tendsto (fun k : ℕ => A.d x (A.act (k • v) x) / k) atTop (𝓝 (A.tau v)) := by
  apply tendsto_order.mpr
  constructor
  · intro b low
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    refine low.trans_le ((le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr ?_)
    rw [mul_comm,← A.power]
    exact A.tau_le _ _
  intro b high
  obtain ⟨y,ey⟩ := A.approx v (show 0 < b - A.tau v by linarith)
  have h : 0 < b - A.d y (A.act v y) := by linarith
  obtain ⟨N,g⟩ := exists_nat_gt (2*A.d x y / (b-A.d y (A.act v y)))
  filter_upwards [eventually_gt_atTop N] with k hk
  have kp : 0 < k := by omega
  apply (div_lt_iff₀ (Nat.cast_pos.mpr kp)).mpr
  have u := (div_lt_iff₀ h).mp (g.trans (Nat.cast_lt.mpr hk))
  have z := A.tri y (A.act (k • v) y) (A.act (k • v) x)
  rw [A.iso,A.symm y x] at z
  linarith only [u,z,A.tri x y (A.act (k • v) x),A.steps v y k]

theorem all_directions (pr : A.Proper) {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1 / 2) :
    ∃ x, ∀ v, A.d x (A.act v x) ≤ (1+ε)*A.tau v := by
  obtain ⟨F,p,_,h⟩ := A.fine pr (show 0 < 1 by decide) he small
  refine ⟨F 0,fun v => ?_⟩
  have q := (h v 0).2
  rw [A.symm] at q
  rw [← p 0 v]
  simpa only [one_nsmul,zero_add,sub_zero,Nat.cast_one,div_one] using q

end Action

end
end Quasiflats
