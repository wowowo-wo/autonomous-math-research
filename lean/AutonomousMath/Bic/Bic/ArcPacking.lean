import Bic.ArcCode
import Bic.Identity

/-! # Log packing at most a constant times the square root of the radius -/
noncomputable section
open Finset
namespace Bic.Sector.Arc
variable {R : ℝ} {m : ℕ} {X : Type*} [MetricSpace X] {i : Sector → X}

theorem code_card (hi : ∀ u v, dist (i u) (i v) = gauge u v) (h : Hyper X) (ht : Tight i)
    (hm : 0 < m) (hr : 10000*R ≤ (m:ℝ)^2)
    (S : Finset X) (hx : ∀ x ∈ S, dist x (i o) ≤ R)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) :
    S.card ≤ 2^(52*m) := by
  classical
  let C := Fintype.piFinset (fun _ : Family => records m)
  have hc : C.card ≤ 2^(52*m) := by
    unfold C
    rw [Fintype.card_piFinset,prod_const,card_univ]
    have hg : Fintype.card Family = 4 := by simp [Family]
    rw [hg,show 52*m = 13*m*4 by ring,pow_mul]
    exact Nat.pow_le_pow_left (records_card hm) 4
  let code := fun x s => record m (entry i R m s x)
  apply le_trans _ hc
  apply card_le_card_of_injOn code
  · intro x hx'
    exact Fintype.mem_piFinset.mpr (record_mem hm hr (hx x hx'))
  · intro x hx' y hy' he
    by_contra hne
    have hR := dist_nonneg.trans (hx x hx')
    have he' : ∀ s k, k ≤ m → entry i R m s x k = entry i R m s y k := by
      intro s k hk
      exact record_eq (fun _ hj => rise_lt hm hj hR hr s)
        (fun _ hj => rise_lt hm hj hR hr s) (congrFun he s) hk
    have hd := indistinguishable hi h ht hm hr (hx x hx') (hx y hy') he'
    linarith only [hd,hs x hx' y hy' hne]

theorem log_card (hi : ∀ u v, dist (i u) (i v) = gauge u v) (h : Hyper X) (ht : Tight i)
    (hr : 1 ≤ R) (S : Finset X) (hx : ∀ x ∈ S, dist x (i o) ≤ R)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) :
    Real.log (S.card:ℝ) ≤ 5252 * Real.log 2 * Real.sqrt R := by
  have hp : 0 < R := by linarith
  have hu : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hr
  let m := ⌈100*Real.sqrt R⌉₊
  have hl : 100*Real.sqrt R ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 101*Real.sqrt R := by
    linarith only [hu,show (m:ℝ) < 100*Real.sqrt R+1 from Nat.ceil_lt_add_one (by positivity)]
  have hm : 0 < m := by exact_mod_cast (by linarith : (0:ℝ)<m)
  have hh : 10000*R ≤ (m:ℝ)^2 := by
    have hs' := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow,Real.sq_sqrt hp.le] at hs'
    linarith only [hs']
  have hd := code_card hi h ht hm hh S hx hs
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos S.card with h₀|h₀
  · rw [h₀,Nat.cast_zero,Real.log_zero]; positivity
  have hb : (S.card:ℝ) ≤ (2:ℝ)^(52*m) := by exact_mod_cast hd
  have hv := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hv
  push_cast at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hm' hlog.le]

end Bic.Sector.Arc
