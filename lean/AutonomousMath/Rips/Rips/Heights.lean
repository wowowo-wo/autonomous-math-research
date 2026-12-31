import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Pow

namespace Rips
open Classical Finset
noncomputable section

def box (X : Type) [Fintype X] (m : ℕ) : Finset (X → ℕ) :=
  Fintype.piFinset fun _ => range m

def weight {X : Type} [Fintype X] (M : ℕ) (a : X → ℕ) : ℝ :=
  ∏ x, (1/2:ℝ)^(a x / M)

private def total (M m : ℕ) := ∑ i ∈ range m, (1/2:ℝ)^(i/M)

private theorem factor (X : Type) [Fintype X] (M m : ℕ) :
    ∑ a ∈ box X m, weight M a = (total M m) ^ Fintype.card X := by
  unfold box weight
  rw [← prod_univ_sum (fun _ : X => range m) (fun _ i => (1/2:ℝ)^(i/M)),
    prod_const,card_univ]
  rfl

private theorem base (M Q : ℕ) (hQ : 1 ≤ Q) : (M:ℝ) ≤ total M (M*Q) := by
  have sub : range M ⊆ range (M*Q) := range_mono (Nat.le_mul_of_pos_right M hQ)
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => by positivity)
  have e (i) (hi : i ∈ range M) : (1/2:ℝ)^(i/M) = 1 := by
    rw [Nat.div_eq_of_lt (mem_range.mp hi),pow_zero]
  rw [sum_congr rfl e]
  simp

theorem box_pos (X : Type) [Fintype X] (M Q : ℕ) (hM : 1 ≤ M) (hQ : 1 ≤ Q) :
    0 < ∑ a ∈ box X (M*Q), weight M a := by
  rw [factor]
  exact pow_pos ((Nat.cast_pos.mpr hM).trans_le (base M Q hQ)) _

theorem box_bound (X : Type) [Fintype X] (M Q : ℕ) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (h : 4 * Fintype.card X ≤ 2 ^ Q) :
    ∑ a ∈ box X (M*Q+M), weight M a ≤ 2 * ∑ a ∈ box X (M*Q), weight M a := by
  rw [factor,factor]
  let δ := (1:ℝ)/2^Q
  let A := total M (M*Q+M)
  let B := total M (M*Q)
  have dp : 0 ≤ δ := by unfold δ; positivity
  have dl : δ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := Q)) |>.trans_eq (by norm_num)
  have diff : A ≤ B + M*δ := by
    unfold A B total
    rw [sum_range_add]
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ _i ∈ range M, δ := by
        apply sum_le_sum
        intro i _
        have e : Q ≤ (M*Q+i)/M := (Nat.le_div_iff_mul_le hM).mpr
          (by rw [Nat.mul_comm]; omega)
        unfold δ
        simpa only [div_pow,one_pow] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) e
      _ = _ := by simp
  have bp : (M:ℝ) ≤ B := base M Q hQ
  have ap : 0 ≤ A := by unfold A total; exact sum_nonneg fun i _ => by positivity
  have ab : A * (1 + -δ) ≤ B := by
    nlinarith [mul_le_mul_of_nonneg_right diff (sub_nonneg.mpr dl),
      mul_le_mul_of_nonneg_right bp dp,mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sq_nonneg δ)]
  have d : (Fintype.card X:ℝ)*δ ≤ 1/2 := by
    have hc : 4 * (Fintype.card X:ℝ) ≤ 2^Q := by exact_mod_cast h
    unfold δ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have p : (1:ℝ)/2 ≤ (1 + -δ)^Fintype.card X := by
    refine le_trans ?_ (one_add_mul_le_pow (a := -δ) (by linarith) _)
    linarith
  have t := pow_le_pow_left₀ (mul_nonneg ap (by linarith : 0 ≤ 1 + -δ)) ab (Fintype.card X)
  rw [mul_pow] at t
  change A ^ Fintype.card X ≤ 2 * B ^ Fintype.card X
  linarith only [t,mul_le_mul_of_nonneg_left p (pow_nonneg ap (Fintype.card X))]

theorem weight_le {X : Type} [Fintype X] (M : ℕ) (hM : 1 ≤ M)
    (a b : X → ℕ) (S : Finset X) (hb : ∀ x, b x ≤ a x + M)
    (he : ∀ x ∉ S, b x = a x) : weight M a ≤ 2^S.card * weight M b := by
  have eq : (2:ℝ)^S.card = ∏ x : X, if x ∈ S then (2:ℝ) else 1 := by
    rw [← prod_filter]
    simp
  unfold weight
  rw [eq,← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  split
  · have e := Nat.div_le_div_right (c := M) (hb i)
    rw [Nat.add_div_right _ hM] at e
    have t := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) e
    rw [pow_succ] at t
    linarith
  · rename_i h
    rw [he i h,one_mul]

end
end Rips
