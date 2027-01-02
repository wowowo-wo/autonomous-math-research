import Bic.OrderedTrial
import Bic.Counting

/-! # Slopes at the same offset occupy a short interval -/
noncomputable section
open Finset
namespace Bic.Rank.Grid

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X}
  {L D ε ρ κ e r : ℝ} {n : ℕ} {W : Idx → ℝ} {S : Finset Idx}

lemma fixed_offset (H : Regime L D ε ρ κ) (hr : 0 < r)
    (hh : ∀ i ∈ S, Chosen a b L D κ ε ρ i (W i) r)
    (hc : ∀ i ∈ S, ∀ j ∈ S, |W i-W j| ≤ r/4)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i.2 = j.2) (hd : r ≤ D) :
    (S.card:ℝ) ≤ 786432*D/r := by
  have hp := H.pos
  have he := H.eps
  have hb (i : Idx) (hi : i ∈ S) (j : Idx) (hj : j ∈ S) :
      ((i.1:ℝ)-j.1)*r ≤ 524288*D := by
    have hs := (hh i hi).slope (hh j hj) (hoff i hi j hj) (hc i hi j hj)
    have hl := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self _) hr.le) hs
    unfold tilt at hl
    rw [← sub_div,div_mul_eq_mul_div,div_lt_iff₀ hp] at hl
    apply le_of_mul_le_mul_right _ he
    linarith only [hl]
  have hw := index_width S Prod.fst hr.le (by positivity) hb
  have hin : Set.InjOn Prod.fst (↑S : Set Idx) := by
    intro i hi j hj hij
    exact Prod.ext hij (hoff i hi j hj)
  rw [card_image_of_injOn hin] at hw
  rw [le_div_iff₀ hr]
  linarith only [hw,hd,hp]

lemma short_offsets (H : Regime L D ε ρ κ) (hr : 0 < r) (hl : ρ ≤ r) (hd : r ≤ D)
    (hh : ∀ i ∈ S, Chosen a b L D κ ε ρ i (W i) r)
    (hc : ∀ i ∈ S, ∀ j ∈ S, |W i-W j| ≤ r/4)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, offset ρ i.2 - offset ρ j.2 ≤ 3*r) :
    (S.card:ℝ) ≤ 3145728*D/ρ := by
  have hp := H.mesh
  have hD := H.pos
  have hb (i : Idx) (hi : i ∈ S) (j : Idx) (hj : j ∈ S) :
      ((i.2:ℝ)-j.2)*ρ ≤ 3*r := by
    have ht := hoff i hi j hj
    unfold offset at ht
    linarith only [ht]
  have hw := index_width S Prod.snd hp.le (by positivity) hb
  have ht := count_by (S := S) Prod.snd (fun i hi => mem_image_of_mem Prod.snd hi)
    (fun _ => 786432*D/r) (by
      intro k _
      refine fixed_offset H hr (W := W) (fun i hi => hh i (mem_filter.mp hi).1)
        (fun i hi j hj => hc i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) ?_ hd
      intro i hi j hj
      exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ hr] at ht
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hr
  linarith only [mul_le_mul_of_nonneg_right ht hp.le,
    mul_le_mul_of_nonneg_right hw hD.le,mul_le_mul_of_nonneg_right hl hD.le]

theorem bin_bound (H : Trial a b L D ε ρ κ e) (hn : ¬ PathBlock a b L (16*ε) n)
    (hr : 0 < r) (hl : ρ ≤ r) (hd : r ≤ D)
    (hh : ∀ i ∈ S, Chosen a b L D κ ε ρ i (W i) r)
    (hc : ∀ i ∈ S, ∀ j ∈ S, |W i-W j| ≤ r/4) :
    (S.card:ℝ) ≤ n * (3145728*D/ρ) := by
  have hp := H.mesh
  have hD := H.pos
  by_contra! h
  obtain ⟨f,hf,hs⟩ := separate S (fun i => offset ρ i.2) (3*r) (3145728*D/ρ)
    (by positivity) (by
      intro u
      refine short_offsets H.toRegime hr hl hd (W := W) (fun i hi => hh i (mem_filter.mp hi).1)
        (fun i hi j hj => hc i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) ?_
      intro i hi j hj
      linarith only [(mem_filter.mp hi).2.2,(mem_filter.mp hj).2.1]) n h
  exact hn (selection H f (fun i => hh _ (hf i)) (fun i j => hc _ (hf i) _ (hf j)) hs)

end Bic.Rank.Grid
