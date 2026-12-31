import Rips.Injection
import Rips.Moment
namespace Rips
open Finset Classical
noncomputable section

theorem pivot_tail {X : Type} [Fintype X] [Nonempty X] (d : X → ℤ) (M k Q : ℕ)
    (hm : k+1 ≤ M) (hq : 1 ≤ Q) (hn : 4 * Fintype.card X ≤ 2^Q)
    (p : ℝ) (hp : 0 ≤ p) (he : 8*((k:ℝ)+1) ≤ p*M) (h : ℕ) :
    (∑ a ∈ (box X (M*Q)).filter (fun a => h < (near (score d a) k).card), weight M a) ≤
      p^h * (∑ a ∈ box X (M*Q), weight M a) := by
  have hM : 1 ≤ M := by omega
  cases h with
  | zero =>
    rw [pow_zero,one_mul]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => weight_nonneg M _)
  | succ h =>
    let B := M/(k+1)
    have bh : 1 ≤ B := Nat.div_pos hm (by omega)
    have bp : 0 < (B:ℝ) := by exact_mod_cast bh
    have bm : B*(k+1) ≤ M := Nat.div_mul_le_self _ _
    have bm' : M ≤ 2*B*(k+1) := by
      have e : M < (B+1)*(k+1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mp
        (show M/(k+1) < B+1 from Nat.lt_succ_self B)
      exact e.le.trans (Nat.mul_le_mul_right _ (by omega))
    have e' : (M:ℝ) ≤ 2*B*((k:ℝ)+1) := by exact_mod_cast bm'
    have t : 4 ≤ (B:ℝ)*p := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ)+1)
      linarith only [he,mul_le_mul_of_nonneg_left e' hp]
    apply le_of_mul_le_mul_left _ (pow_pos bp (h+1))
    apply (amplify d k (h+1) M B Q hM bm).trans
    apply le_trans (mul_le_mul_of_nonneg_left (box_bound X M Q hM hq hn) (by positivity))
    rw [← mul_assoc,← mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (box_pos X M Q hM hq).le
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) t (h+1))
    rw [pow_succ,pow_succ]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) h]

end
end Rips
