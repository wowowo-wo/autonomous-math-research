import HellyGap.Planar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The diameter bounds with the natural logarithm -/

namespace HellyGap.Planar

variable {V : Type} {G : SimpleGraph V} {D a : ℕ}

private theorem log_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ 2 * Real.log (1+x) := by
  have h : 0 < 1+x := by linarith
  have he : 1-(1+x)⁻¹ = x/(1+x) := by
    rw [eq_div_iff h.ne', sub_mul,one_mul,inv_mul_cancel₀ h.ne']
    ring
  have hl := Real.one_sub_inv_le_log_of_pos h
  rw [he] at hl
  have hs : x/2 ≤ x/(1+x) := div_le_div_of_nonneg_left hx h (by linarith)
  linarith

private theorem log_dyadic_upper {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hx' : x < 2^(m+1)) :
    Real.log (1+x) ≤ 2 * (1+(m:ℝ)) := by
  have hh := one_le_pow₀ (n := m+1) (by norm_num : (1:ℝ) ≤ 2)
  have h : 1+x ≤ (2:ℝ)^(m+2) := by rw [pow_succ]; linarith
  have he := Real.log_le_log (by linarith : 0 < 1+x) h
  rw [Real.log_pow] at he
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine he.trans ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ?_)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem log_dyadic_lower {x : ℝ} {m : ℕ} (hx : 1 ≤ x) (hx' : 2^m ≤ x) :
    1+(m:ℝ) ≤ 4 * Real.log (1+x) := by
  have h₂ : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this ⊢
    exact this
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 1+x)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 2^m) (by linarith : 2^m ≤ 1+x)
  rw [Real.log_pow] at hh
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m)]

/-- Comparison with the expression in the diameter theorem, including `D < a`. -/
theorem logarithm (D : ℕ) (ha : 0 < a) :
    a * Real.log (1+(D:ℝ)/a) ≤ 2 * diameterScale D a ∧
    (diameterScale D a : ℝ) ≤ 4 * (a * Real.log (1+(D:ℝ)/a)) := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  let m := Nat.log 2 (D/a)
  let x := (D:ℝ)/a
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) h.le
  have he : x*a = D := div_mul_cancel₀ _ h.ne'
  have hb : x < 2^(m+1) := by
    apply (div_lt_iff₀ h).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D/a))
  have hs : (diameterScale D a : ℝ) = min (D:ℝ) ((1+(m:ℝ))*a) := by
    simp only [diameterScale,m,Nat.cast_min,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [hs]
  constructor
  · have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+x)
    have hl₁ := mul_le_mul_of_nonneg_right (by linarith : Real.log (1+x) ≤ x) h.le
    have hl₂ := mul_le_mul_of_nonneg_right (log_dyadic_upper hx hb) h.le
    rw [min_def]
    split <;> linarith [Nat.cast_nonneg (α := ℝ) D]
  rcases le_total D a with le|le
  · have hx' : x ≤ 1 := (div_le_iff₀ h).mpr (by rw [one_mul]; exact_mod_cast le)
    apply (min_le_left _ _).trans
    have hl := mul_le_mul_of_nonneg_right (log_small hx hx') h.le
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hx' : 1 ≤ x := (le_div_iff₀ h).mpr (by rw [one_mul]; exact_mod_cast le)
  have hp : 2^m ≤ x := by
    apply (le_div_iff₀ h).mpr
    have hd : 1 ≤ D/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa using le)
    exact_mod_cast (Nat.le_div_iff_mul_le ha).mp (Nat.pow_log_le_self 2 (show D/a ≠ 0 by omega))
  apply (min_le_right _ _).trans
  linarith [mul_le_mul_of_nonneg_right (log_dyadic_lower hx' hp) h.le]

/-- All graphs satisfy the logarithmic diameter upper bound. -/
theorem upper_log [Finite V] (hg : G.Connected) (ha : 0 < a)
    (hd : G.diam ≤ D) (he : equalGap G ≤ a) :
    (hellyGap G : ℝ) ≤ 1792 * (a * Real.log (1+(D:ℝ)/a)) := by
  have h : (hellyGap G : ℝ) ≤ 448 * diameterScale D a := by exact_mod_cast upper hg ha hd he
  linarith [(logarithm D ha).2]

/-- A planar bipartite graph of maximum degree four realizes the lower bound. -/
theorem lower_log (hD : 2 ≤ D) (ha : 0 < a) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ InGrid G D ∧ G.IsBipartite ∧
      (∀ p, Nat.card (G.neighborSet p) ≤ 4) ∧ Nat.card V ≤ D^2 ∧
      G.diam ≤ D ∧ equalGap G ≤ a ∧
      a * Real.log (1+(D:ℝ)/a) ≤ 20 * hellyGap G ∧
      (1024*a ≤ D → a * Real.log (1+(D:ℝ)/a) ≤ 20 * tripleGap G) := by
  obtain ⟨V,i,G,c,g,b,d,n,h,e,u,t⟩ := lower hD ha
  have scale (r : ℕ) (le : diameterScale D a ≤ 10*r) :
      a * Real.log (1+(D:ℝ)/a) ≤ 20 * r := by
    have : (diameterScale D a : ℝ) ≤ 10 * r := by exact_mod_cast le
    linarith [(logarithm D ha).1]
  exact ⟨V,i,G,c,g,b,d,n,h,e,scale _ u,fun h => scale _ (t h)⟩

end HellyGap.Planar
