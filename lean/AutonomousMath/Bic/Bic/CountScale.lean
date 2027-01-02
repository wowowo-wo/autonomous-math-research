import Bic.CountBin

/-! # Grouping by the center and the scale -/
noncomputable section
open Finset
namespace Bic.Rank.Grid
variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X}
  {L D ε ρ κ e r : ℝ} {n : ℕ} {W : Idx → ℝ} {S : Finset Idx}

def bin (r w : ℝ) := ⌊4*w/r⌋₊

lemma bin_gap {w z : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (he : bin r w = bin r z) : |w-z| ≤ r/4 := by
  unfold bin at he
  have h₁ := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity : 0 ≤ 4*w/r))
  have h₂ := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity : 0 ≤ 4*z/r))
  have h₃ := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (4*w/r))
  have h₄ := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (4*z/r))
  rw [he] at h₁ h₃
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma scale_bound (H : Trial a b L D ε ρ κ e) (hn : ¬ PathBlock a b L (16*ε) n)
    (hr : 0 < r) (hl : ρ ≤ r)
    (hh : ∀ i ∈ S, Chosen a b L D κ ε ρ i (W i) r) :
    (S.card:ℝ)*r*ρ ≤ 15728640*n*L*D := by
  have hp := H.mesh
  have hd := H.pos
  have hL := H.len
  rcases S.eq_empty_or_nonempty with hS|⟨i,hi⟩
  · rw [hS,card_empty,Nat.cast_zero,zero_mul,zero_mul]; positivity
  have hu := (hh i hi).below
  have hw (j : Idx) (hj : j ∈ S) : 0 ≤ W j := by linarith only [(hh j hj).margin,hd]
  have hm (j : Idx) (hj : j ∈ S) : bin r (W j) ∈ range (bin r L+1) := by
    rw [mem_range]
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith only [(hh j hj).margin',hd]) hr.le
  have ht := count_by _ hm (fun _ => (n:ℝ)*(3145728*D/ρ)) (by
    intro k _
    refine bin_bound H hn hr hl (by linarith) (W := W)
      (fun j hj => hh j (mem_filter.mp hj).1) ?_
    intro j hj l hlj
    exact bin_gap hr (hw j (mem_filter.mp hj).1) (hw l (mem_filter.mp hlj).1)
      ((mem_filter.mp hj).2.trans (mem_filter.mp hlj).2.symm))
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,← mul_div_assoc,
    ← mul_div_assoc,le_div_iff₀ hp] at ht
  have hb : ((bin r L:ℝ)+1)*r ≤ 5*L := by
    unfold bin
    linarith only [(le_div_iff₀ hr).mp (Nat.floor_le (by positivity : 0 ≤ 4*L/r)),
      H.diameter,hu,hL]
  linarith only [mul_le_mul_of_nonneg_right ht hr.le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (n:ℝ)*D)]

lemma dyadic_sum (m : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    ∑ k ∈ range m, C/(2:ℝ)^(k+1) ≤ C := by
  have hs := sum_range_sub (fun k => -(C/(2:ℝ)^k)) m
  have hh (k : ℕ) : - (C/(2:ℝ)^(k+1)) - -(C/2^k) = C/2^(k+1) := by
    rw [pow_succ]; field_simp; ring
  simp_rw [hh] at hs
  rw [hs,pow_zero,div_one]
  linarith only [div_nonneg hc (by positivity : (0:ℝ) ≤ 2^m)]

theorem all_scales (H : Trial a b L D ε ρ κ e) (hn : ¬ PathBlock a b L (16*ε) n)
    (hh : ∀ i ∈ S, Sample a b L D κ ε ρ i (W i)) :
    (S.card:ℝ)*ρ^2 ≤ 15728640*n*L*D := by
  classical
  have hp := H.mesh
  have hd := H.pos
  have hL := H.len
  have ht (i : Idx) (hi : i ∈ S) := (hh i hi).choose_scale H.toRegime
  choose! f hf using ht
  have hm (j : Idx) (hj : j ∈ S) : f j ∈ range (S.sup f+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hj))
  let C := 15728640*(n:ℝ)*L*D/ρ^2
  have hs := count_by f hm (fun k => C/(2:ℝ)^(k+1)) (by
    intro k _
    have hb := scale_bound H hn (step_pos hp (k+1)) (step_base hp (k+1))
      (S := S.filter (fun j => f j = k)) (W := W) (by
        intro j hj
        rw [← (mem_filter.mp hj).2]
        exact hf j (mem_filter.mp hj).1)
    unfold step at hb
    unfold C
    rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    linarith only [hb])
  exact (le_div_iff₀ (by positivity : 0 < ρ^2)).mp
    (hs.trans (dyadic_sum _ C (by unfold C; positivity)))

end Bic.Rank.Grid
