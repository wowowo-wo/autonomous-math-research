import HellyGap.ScaledSize
import HellyGap.PlanarLog

/-! The dependence on order and error in natural logarithms. -/
namespace HellyGap

variable {n a : ℕ}

private theorem compress (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1 + 4*x) ≤ 4 * Real.log (1+x) := by
  have h : 1 + 4*x ≤ (1+x)^4 := by
    simpa using one_add_mul_le_pow (by linarith : -2 ≤ x) 4
  have hh := Real.log_le_log (by linarith : 0 < 1+4*x) h
  simpa [Real.log_pow] using hh

private theorem expand (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1+2*(1+x)) ≤ 2 + Real.log (1+x) := by
  have h := Real.log_le_log (by linarith : 0 < 1+2*(1+x))
    (by linarith : 1+2*(1+x) ≤ 3 * (1+x))
  rw [Real.log_mul (by norm_num) (by linarith)] at h
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

private theorem scale_lower (a n : ℕ) (ha : 0 < a) :
    (a:ℝ) * Nat.log 2 (n/a) ≤ 4 * (a * Real.log (1+(n:ℝ)/a)) := by
  refine le_trans ?_ (Planar.logarithm n ha).2
  norm_cast
  refine le_min ?_ (by rw [mul_comm]; exact Nat.mul_le_mul_right a (by omega))
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le ha).mp (Nat.log_le_self _ _)

def orderScale (n a : ℕ) := min n (a * (1 + Nat.log 2 (Nat.log 2 (n/a))))

noncomputable def orderLog (n a : ℕ) : ℝ :=
  a * Real.log (1 + Real.log (1+(n:ℝ)/a))

theorem order_comparison (n : ℕ) (ha : 0 < a) :
    orderLog n a ≤ 4 * orderScale n a ∧ (orderScale n a : ℝ) ≤ 32 * orderLog n a := by
  let j := Nat.log 2 (n/a)
  let x := (n:ℝ)/a
  let y := Real.log (1+x)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := Real.log_nonneg (by linarith)
  have jy : (j:ℝ) ≤ 4*y := by
    apply le_of_mul_le_mul_left _ ha'
    rw [mul_left_comm]
    exact scale_lower a n ha
  have yj : y ≤ 2 * (1 + (j:ℝ)) := by
    apply le_of_mul_le_mul_left _ ha'
    refine (Planar.logarithm n ha).1.trans ?_
    rw [mul_left_comm,mul_comm (a:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right n ((1+j)*a)) (by norm_num)
  have hj : (Nat.log 2 j : ℝ) ≤ 4 * Real.log (1+j) := by
    simpa using scale_lower 1 j (by decide)
  have hd : Real.log (1+(j:ℝ)) ≤ 2 * (1+(Nat.log 2 j : ℝ)) := by
    have hh := (Planar.logarithm j (show 0 < 1 by decide)).1
    simp only [Nat.cast_one, div_one, one_mul,Planar.diameterScale,Nat.div_one,
      mul_one, Nat.cast_min, Nat.cast_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have low : Real.log (1+y) ≤ 4 * (1 + (Nat.log 2 j : ℝ)) := by
    have h := (Real.log_le_log (by linarith : 0 < 1+y) (add_le_add_right yj 1)).trans
      (expand j (by positivity))
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 j)]
  have high : (Nat.log 2 j : ℝ) ≤ 16 * Real.log (1+y) := by
    have h := (Real.log_le_log (by positivity : 0 < 1+(j:ℝ)) (add_le_add_right jy 1)).trans
      (compress y hy)
    linarith
  have h₁ : y ≤ x := by
    unfold y
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith)]
  have h₂ : Real.log (1+y) ≤ y := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+y by linarith)]
  have eq : (a:ℝ)*x = (n:ℝ) := mul_div_cancel₀ _ ha'.ne'
  have hy' : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith)
  change (a:ℝ) * Real.log (1+y) ≤ 4 * (orderScale n a : ℝ) ∧
    (orderScale n a : ℝ) ≤ 32 * ((a:ℝ) * Real.log (1+y))
  simp only [orderScale,Nat.cast_min,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor
  · rw [min_def]; split
    · linarith [mul_le_mul_of_nonneg_left (h₂.trans h₁) ha'.le, Nat.cast_nonneg (α := ℝ) n]
    · linarith [mul_le_mul_of_nonneg_left low ha'.le]
  have hi := (Planar.logarithm n ha).2
  simp only [Planar.diameterScale,Nat.cast_min,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hi
  have base : min (n:ℝ) (a:ℝ) ≤ 8 * ((a:ℝ) * Real.log (1+y)) := by
    rcases le_or_gt y 1 with small|big
    · have h : min (n:ℝ) (a:ℝ) ≤ 4 * ((a:ℝ)*y) := by
        refine le_trans (min_le_min le_rfl ?_) hi
        exact le_mul_of_one_le_left ha'.le (by simp)
      have h' := Real.one_sub_inv_le_log_of_pos (show 0 < 1+y by linarith)
      have : 1/2 ≤ (1+y)⁻¹ := (le_inv_comm₀ (by norm_num) (by linarith)).mpr (by norm_num; linarith)
      have : y ≤ 2 * Real.log (1+y) := by
        nlinarith [inv_mul_cancel₀ (show 1+y ≠ 0 by linarith), mul_le_mul_of_nonneg_right this hy]
      linarith [mul_le_mul_of_nonneg_left this ha'.le]
    · have h := Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ 1+y by linarith)
      have h' := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      norm_num at h'
      apply (min_le_right _ _).trans
      nlinarith
  rw [min_def] at base
  split at base
  · apply (min_le_left _ _).trans
    linarith [mul_nonneg ha'.le hy']
  apply (min_le_right _ _).trans
  linarith [mul_le_mul_of_nonneg_left high ha'.le, mul_nonneg ha'.le hy']

theorem order_upper_log {V : Type} [Finite V] {G : SimpleGraph V} (hg : G.Connected)
    (ha : 0 < a) (hn : Nat.card V ≤ n) (he : equalGap G ≤ a) (ht : tripleGap G ≤ a) :
    (hellyGap G : ℝ) ≤ 832 * orderLog n a := by
  have h : (hellyGap G : ℝ) ≤ 26 * (orderScale n a : ℝ) := by
    exact_mod_cast order_upper hg ha hn he ht
  linarith [(order_comparison n ha).2]

theorem order_lower_log (ha : 0 < a) (hn : 4 ≤ n) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ Nat.card V ≤ n ∧
      equalGap G ≤ a ∧ tripleGap G ≤ a ∧ orderLog n a ≤ 680 * (hellyGap G : ℝ) := by
  obtain ⟨V,f,G,c,h,e,t,b⟩ := order_examples ha hn
  refine ⟨V,f,G,c,h,e,t,?_⟩
  have hb : (orderScale n a : ℝ) ≤ 170 * (hellyGap G : ℝ) := by exact_mod_cast b
  linarith [(order_comparison n ha).1]

end HellyGap
