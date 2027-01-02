import Bic.CountScale
import Mathlib.Analysis.Real.Sqrt

/-! # Fifth-power comparison with quadratic dependence on the rank -/
noncomputable section
open Set
namespace Bic.Rank
variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X}
    {L D ε ρ κ e : ℝ} {n : ℕ}

lemma Trial.combine (H : Trial a b L D ε ρ κ e) (hn : ¬ PathBlock a b L (16*ε) n) :
    D^5 ≤ 2^76 * (n:ℝ)^2 * ε * L^4 := by
  obtain ⟨S,W,hs,hw⟩ := Grid.samples H
  have ht := Grid.all_scales H hn hw
  have hd := H.pos
  have hL := H.len
  have hp := H.mesh
  have he := H.eps
  have h : D^2*ρ ≤ 2^38*(n:ℝ)*L^2*ε := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_right hs hp.le,
      mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ L*ε),
      show 0 ≤ (n:ℝ)*L^2*D*ε by positivity]
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,H.grid] at hsq
  apply le_of_mul_le_mul_right _ he
  linarith only [hsq]

lemma large_mesh (hL : 0 < L) (hD : 0 < D) (he : 0 < ε) (hd : D ≤ 4*L)
    (hn : 1 ≤ n) (hg : ρ^2 = ε*D) (h : D^2 ≤ 1000000*ρ*L) :
    D^5 ≤ 2^76*(n:ℝ)^2*ε*L^4 := by
  have hh := pow_le_pow_left₀ (sq_nonneg D) h 2
  have ht : D^3 ≤ 1000000000000*ε*L^2 := by
    apply le_of_mul_le_mul_right _ hD
    linarith only [hh,congrArg (fun t : ℝ => t*L^2) hg]
  have hm := mul_le_mul ht (pow_le_pow_left₀ hD.le hd 2) (sq_nonneg D) (by positivity)
  have hh' : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  linarith only [hm,mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ ε*L^4),
    show 0 ≤ ε*L^4 by positivity]

/-- Large chord excess either satisfies the fifth-power estimate or forces
n+1 isolated matched pairs with all terminals on the two paths. -/
theorem fifth_or_block (hL : 0 < L) (ha : RoughTest a L e) (hb : RoughTest b L e)
    (he : 0 < ε) (he' : e ≤ ε) (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc 0 L)
    (hD : D ≤ excess a b L u) (hd : 8*e < D) :
    D^5 ≤ 2^76*(n:ℝ)^2*ε*L^4 ∨ PathBlock a b L (16*ε) n := by
  have he₀ : 0 ≤ e := by simpa using ha.speed u hu u hu
  have hp : 0 < D := by linarith
  have hdiam : D ≤ 4*L := by
    obtain ⟨h₁,h₂⟩ := rough_tent hL ha hb u hu
    linarith only [hD,h₁,h₂,hd]
  let ρ := Real.sqrt (ε*D)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hg : ρ^2 = ε*D := Real.sq_sqrt (by positivity)
  rcases le_total (D^2) (1000000*ρ*L) with hh|hh
  · exact Or.inl (large_mesh hL hp he hdiam hn hg hh)
  have H : Trial a b L D ε ρ (D/L^2) e :=
    ⟨⟨hL,hp,he,hρ,by positivity,hh,hdiam,hg,div_mul_cancel₀ _ (by positivity)⟩,
      he',ha,hb,u,hu,hD⟩
  exact or_iff_not_imp_right.mpr H.combine

theorem fifth_of_rank {δ : ℝ} (h : JL X (n+1) δ) (hδ : 0 ≤ δ)
    (hL : 0 < L) (ha : RoughTest a L e) (hb : RoughTest b L e)
    (he : 0 < ε) (he' : e ≤ ε) (hδ' : δ ≤ ε)
    (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc 0 L) (hd : 8*e < excess a b L u) :
    (excess a b L u)^5 ≤ 2^76*(n:ℝ)^2*ε*L^4 := by
  rcases fifth_or_block hL ha hb he he' hn hu le_rfl hd with ht|⟨_,_,_,_,B,_,_⟩
  · exact ht
  exact (B.impossible h hδ (by linarith)).elim

end Bic.Rank
