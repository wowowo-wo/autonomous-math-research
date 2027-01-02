import Bic.Grid

/-! # The lower bound for the number of good labels -/
noncomputable section
open Finset
namespace Bic.Rank.Grid

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X} {L D ε ρ κ e : ℝ}

def U (a b : ℝ → X) (L D κ ε ρ : ℝ) (i j : ℕ) :=
  peak a b L κ (tilt D ε i) (j*ρ)

def mass (a b : ℝ → X) (L D κ ε ρ : ℝ) (x : Idx) :=
  U a b L D κ ε ρ x.1 (x.2+2)+U a b L D κ ε ρ x.1 x.2-
    2*U a b L D κ ε ρ x.1 (x.2+1)+12*ε

lemma mesh_point (H : Trial a b L D ε ρ κ e) {i j : ℕ}
    (hi : i < rows D L ε) (hj : j ≤ cols D ρ + 1) :
    ∃ w, Touch a b L D ε κ (tilt D ε i) (j*ρ) w := by
  have hd := H.pos
  have he := H.eps
  have hp := H.mesh
  exact H.find (by unfold tilt; positivity) (row_upper H.toRegime hi)
    (by positivity) (col_upper H.toRegime hj)

lemma mass_bound (H : Trial a b L D ε ρ κ e) :
    ∑ x ∈ rect L D ε ρ, mass a b L D κ ε ρ x ≤ (rect L D ε ρ).card * (780*ε) := by
  unfold rect
  rw [sum_product,card_product,card_range,card_range,Nat.cast_mul,mul_assoc]
  have row (i : ℕ) (hi : i ∈ range (rows D L ε)) :
      ∑ j ∈ range (cols D ρ), mass a b L D κ ε ρ (i,j) ≤
      (cols D ρ:ℝ)*(780*ε) := by
    have hk := mem_range.mp hi
    apply row_mass H.toRegime (U a b L D κ ε ρ i)
    · obtain ⟨_,h₀⟩ := mesh_point H hk (Nat.zero_le _)
      obtain ⟨_,h₁⟩ := mesh_point H hk (j := 1) (by omega)
      exact h₀.le_adjacent H h₁ (by simp [abs_of_pos H.mesh])
    · obtain ⟨_,h₀⟩ := mesh_point H hk (j := cols D ρ+1) le_rfl
      obtain ⟨_,h₁⟩ := mesh_point H hk (j := cols D ρ) (by omega)
      apply h₀.le_adjacent H h₁
      push_cast
      rw [show ((cols D ρ:ℝ)+1)*ρ-cols D ρ*ρ = ρ by ring,abs_of_pos H.mesh]
  simpa only [sum_const,nsmul_eq_mul,card_range] using sum_le_sum row

structure Sample (a b : ℝ → X) (L D κ ε ρ : ℝ) (x : Idx) (w : ℝ) : Prop extends
    Touch a b L D ε κ (tilt D ε x.1) (offset ρ x.2) w where
  low : err a b L κ (tilt D ε x.1) (offset ρ x.2) (w+ρ) +
    err a b L κ (tilt D ε x.1) (offset ρ x.2) (w-ρ) ≤ 32768*ε

lemma mass_test (H : Trial a b L D ε ρ κ e) {x : Idx} (hx : x ∈ rect L D ε ρ) :
    0 ≤ mass a b L D κ ε ρ x ∧
      (mass a b L D κ ε ρ x ≤ 32768*ε → ∃ w, Sample a b L D κ ε ρ x w) := by
  obtain ⟨hi,hj⟩ := mem_product.mp hx
  rw [mem_range] at hi hj
  obtain ⟨_,hl⟩ := mesh_point H hi (j := x.2) (by omega)
  obtain ⟨w,hm⟩ := mesh_point H hi (j := x.2+1) (by omega)
  obtain ⟨_,hr⟩ := mesh_point H hi (j := x.2+2) (by omega)
  unfold mass U
  push_cast at hm hr ⊢
  rw [show (x.2:ℝ)*ρ = (x.2+1:ℝ)*ρ-ρ by ring] at hl
  rw [show (x.2+2:ℝ)*ρ = (x.2+1:ℝ)*ρ+ρ by ring] at hr
  have he := hm.error_pair H hl hr
  rw [show (x.2+1:ℝ)*ρ+ρ = (x.2+2:ℝ)*ρ by ring,
    show (x.2+1:ℝ)*ρ-ρ = (x.2:ℝ)*ρ by ring] at he
  refine ⟨le_trans ?_ he,fun hh => ⟨w,hm,he.trans hh⟩⟩
  have hs := H.toRegime.mesh_small
  have hp := H.mesh
  exact add_nonneg
    (sub_nonneg.mpr (hm.upper _ (hm.zone hm.width (abs_le.mpr ⟨by linarith,by linarith⟩))))
    (sub_nonneg.mpr (hm.upper _ (hm.zone hm.width (abs_le.mpr ⟨by linarith,by linarith⟩))))

end Bic.Rank.Grid
