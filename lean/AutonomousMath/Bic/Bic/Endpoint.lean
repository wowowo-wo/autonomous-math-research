import Bic.Contact

/-! # A length-independent estimate near either endpoint -/
noncomputable section
open Set
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {L e q δ t : ℝ} {a b : ℝ → X} {n : ℕ}

/-- The comparison is normalized at the earlier time, even for very long segments. -/
private lemma rescale (n : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ 2*c^exponent n ∧
    (exponent n : ℝ)*(1-c) = 1/2 := by
  have hp : (1:ℝ) ≤ exponent n := by exact_mod_cast exponent_pos n
  let d := (1/2:ℝ)/exponent n
  have h : 0 < (exponent n : ℝ) := by linarith
  have hd : d ≤ 1/2 := by unfold d; rw [div_le_iff₀ h]; linarith
  have he : (exponent n : ℝ) * d = 1/2 := mul_div_cancel₀ _ h.ne'
  have hh : 0 ≤ d := by unfold d; positivity
  refine ⟨1 + -d,by linarith,by linarith,?_,by linarith⟩
  linarith only [he,one_add_mul_le_pow (by linarith : -2 ≤ -d) (exponent n)]

lemma excess_split (a b : ℝ → X) (L t : ℝ) (ht : 0 < t) :
    excess a b L t = excess a b (2*t) t + excess a b L (2*t)/2 := by
  unfold excess chord
  have h : t * ((dist (a (2*t)) (b (2*t)) - dist (a 0) (b 0)) / (2*t)) =
      (dist (a (2*t)) (b (2*t)) - dist (a 0) (b 0))/2 := by field_simp
  rw [h]
  ring

theorem initial_bound (h : JL X (n+1) δ) (hd : 0 ≤ δ)
    (ha : RoughTest a L e) (hb : RoughTest b L e)
    (ht : 0 < t) (ht' : t ≤ L) (hq : 0 < q) (hq' : q ≤ 1/4)
    (he : 8*(δ+e) ≤ t*q^exponent n) :
    excess a b L t ≤ 1024 * (exponent n : ℝ) * t*q := by
  have hL := ht.trans_le ht'
  have hp : (1:ℝ) ≤ exponent n := by exact_mod_cast exponent_pos n
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L/t) (by norm_num : (1:ℝ) < 2)
  replace hk := (div_lt_iff₀ ht).mp hk
  induction k generalizing t q with
  | zero =>
    rw [pow_zero,one_mul] at hk
    exact False.elim (not_lt_of_ge ht' hk)
  | succ k ih =>
    rcases le_or_gt L (2*t) with hsmall | hlarge
    · have h' := he.trans (mul_le_mul_of_nonneg_right ht' (pow_pos hq _).le)
      apply (global_bound h hd hL ha hb hq hq' h' t ⟨ht.le,ht'⟩).trans
      linarith only [mul_le_mul_of_nonneg_right hsmall hq.le,
        mul_le_mul_of_nonneg_right hp (mul_pos ht hq).le,mul_pos ht hq]
    obtain ⟨c,hc,hc',hc₁,hc₂⟩ := rescale n
    have h₂ : 0 < 2*t := by positivity
    have h₃ : 8*(δ+e) ≤ 2*t*(q*c)^exponent n := by
      rw [mul_pow]
      linarith only [he,mul_le_mul_of_nonneg_left hc₁ (mul_pos ht (pow_pos hq (exponent n))).le]
    have h₄ := ih h₂ hlarge.le (mul_pos hq hc)
      (by linarith only [hq', mul_le_mul_of_nonneg_left hc' hq.le]) h₃
      (by rw [pow_succ] at hk; linarith)
    have h₅ := global_bound h hd h₂ (ha.restrict hlarge.le) (hb.restrict hlarge.le)
      hq hq' (he.trans (mul_le_mul_of_nonneg_right (by linarith : t ≤ 2*t) (pow_pos hq _).le))
      t ⟨ht.le,by linarith⟩
    rw [excess_split a b L t ht]
    linarith only [h₄,h₅,congrArg (fun z : ℝ => z*t*q) hc₂]

lemma excess_reverse (a b : ℝ → X) (hL : 0 < L) (t : ℝ) :
    excess (fun u => a (L-u)) (fun u => b (L-u)) L (L-t) = excess a b L t := by
  unfold excess chord
  simp only [sub_sub_cancel,sub_zero,sub_self]
  field_simp
  ring

/-- At scale r from the nearer endpoint the precision q costs O(r*q),
uniformly over the total length and over all endpoint distances. -/
theorem finite_rank_tracking (h : JL X (n+1) δ) (hd : 0 ≤ δ)
    (ha : RoughTest a L e) (hb : RoughTest b L e)
    (ht : 0 < min t (L-t)) (hq : 0 < q) (hq' : q ≤ 1/4)
    (he : 8*(δ+e) ≤ min t (L-t)*q^exponent n) :
    excess a b L t ≤ 1024 * (exponent n : ℝ) * min t (L-t)*q := by
  have h₁ := ht.trans_le (min_le_left _ _)
  have h₂ := ht.trans_le (min_le_right _ _)
  rcases le_total t (L-t) with hh|hh
  · rw [min_eq_left hh] at he ⊢
    exact initial_bound h hd ha hb h₁ (by linarith) hq hq' he
  · rw [min_eq_right hh] at he ⊢
    rw [← excess_reverse a b (by linarith : 0 < L)]
    exact initial_bound h hd ha.reverse hb.reverse h₂ (by linarith) hq hq' he

end Bic.Rank
