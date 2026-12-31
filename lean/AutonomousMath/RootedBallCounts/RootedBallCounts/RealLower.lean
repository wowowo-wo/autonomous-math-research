import RootedBallCounts.LowerSharp
import RootedBallCounts.SharpUpper

namespace RootedBallCounts
namespace Graphs
open Real SimpleGraph
open scoped Classical

private theorem size_log {n : ℕ} (hn : 0 < n) :
    Nat.log 2 n * log 2 ≤ log n ∧ log n ≤ (Nat.log 2 n + 1 : ℝ) * log 2 := by
  have l : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have u : (n:ℝ) < 2^(Nat.log 2 n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  obtain ⟨a,b⟩ := And.intro (log_le_log (by positivity) l)
    (log_le_log (Nat.cast_pos.mpr hn) u.le)
  rw [log_pow] at a b
  rw [Nat.cast_add,Nat.cast_one] at b
  exact ⟨a,b⟩

private theorem radius_log {n R : ℕ} (hr : 1 ≤ R) (hn : 2*R ≤ n) :
    log (2*n/R) ≤ 3 * (Nat.log 2 (n/R) : ℝ) := by
  let k := Nat.log 2 (n/R)
  have first : 2 ≤ n/R := (Nat.le_div_iff_mul_le hr).mpr hn
  have low : 1 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr first
  have u : n < 2^(k+1)*R :=
    (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have rp : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have up : (n:ℝ) < 2^(k+1)*R := by exact_mod_cast u
  have b : 2*(n:ℝ)/R ≤ 2^(k+2) := by
    rw [div_le_iff₀ rp,pow_succ _ (k+1)]
    linarith only [up]
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have l := log_le_log (by positivity) b
  rw [log_pow,Nat.cast_add,Nat.cast_ofNat] at l
  have y := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast low
  change _ ≤ 3*(k:ℝ)
  nlinarith

private theorem compare_logs {n r l k z x y : ℝ} (np : 0 ≤ n) (rp : 0 < r)
    (_kl : 1 ≤ k) (lx : x ≤ 2*l) (yl : 0 ≤ y) (yk : y ≤ 3*k)
    (ls : l ≤ r+k) (lp : 0 ≤ l) (zp : 0 ≤ z)
    (count : n*(l+k^2) ≤ (r+k)*z) :
    min (n*x) (n/r*(x+y^2)) ≤ 18*z := by
  by_cases h : k ≤ r
  · apply le_trans (min_le_right _ _)
    have e : x+y^2 ≤ 9*(l+k^2) := by
      nlinarith only [lx,lp,pow_le_pow_left₀ yl yk 2]
    have m := mul_le_mul_of_nonneg_left e np
    rw [div_mul_eq_mul_div,div_le_iff₀ rp]
    linarith only [m,count,mul_le_mul_of_nonneg_right h zp]
  · apply le_trans (min_le_left _ _)
    have h' := le_of_not_ge h
    have u : k*x ≤ 4*(l+k^2) := by
      nlinarith only [lp,mul_le_mul_of_nonneg_left
        (show x ≤ 4*k by linarith) (show 0 ≤ k by linarith)]
    apply le_of_mul_le_mul_left _ (show 0 < k by linarith)
    linarith only [mul_le_mul_of_nonneg_left u np,count,
      mul_le_mul_of_nonneg_right h' zp,mul_nonneg (show 0 ≤ k by linarith) zp]

/-- Convert an integer base-two estimate to the natural logarithm scale. -/
theorem normalize_count {n R K A : ℕ} (hn : 2^20 ≤ n) (hr : 1 ≤ R) (hR : 32*R ≤ n)
    (h : n*(Nat.log 2 n + (Nat.log 2 (n/R))^2) ≤
      A*(R+Nat.log 2 (n/R))*Nat.log 2 K) :
    0 < K ∧ min (n * log n) (cost n R) ≤ (18*A/log 2) * log K := by
  have l : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (by omega : n ≠ 0)).mpr (by norm_num; omega)
  have kp : 0 < K := by
    by_contra! z
    rw [show K = 0 by omega, Nat.log_zero_right,mul_zero] at h
    have p : 0 < n*(Nat.log 2 n+(Nat.log 2 (n/R))^2) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨kp,?_⟩
  have lower : 2 ≤ n/R := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have k : 1 ≤ Nat.log 2 (n/R) := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (by omega)).mpr lower
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have rp : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have y : 0 ≤ log (2*n/R) := log_nonneg ((le_div_iff₀ rp).mpr (by
    rw [one_mul]
    exact_mod_cast (show R ≤ 2*n by omega)))
  have x : log n ≤ 2*(Nat.log 2 n : ℝ) := by
    have a : (1:ℝ) ≤ Nat.log 2 n := by exact_mod_cast l
    have b := (size_log (show 0 < n by omega)).2
    have c := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith
  have z := compare_logs (k := Nat.log 2 (n/R)) (z := (A:ℝ) * Nat.log 2 K) np.le rp
    (by exact_mod_cast k) x y (radius_log hr (by omega))
    (by exact_mod_cast Estimate.log_split (show 0 < n by omega) hr)
    (Nat.cast_nonneg _) (by positivity) (by
      rw [← mul_assoc,mul_comm _ (A:ℝ)]
      exact_mod_cast h)
  rw [← mul_assoc 18] at z
  apply z.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (size_log kp).1 (by positivity)

/-- The same normalization as the degree-bounded upper theorem, with natural
logarithms. No inputs about counts or existence of high-girth graphs. -/
theorem sharp_lower {n R : ℕ} (hn : 2^20 ≤ n) (hr : 1 ≤ R) (hR : 32*R ≤ n) :
    ∃ K : ℕ, 0 < K ∧ SubcubicFamily n R K ∧
      min (n * log n) (cost n R) ≤ (18*2^20/log 2) * log K := by
  obtain ⟨K,fam,h⟩ := uniform_subcubic_lower hn hr hR
  obtain ⟨hp,l⟩ := normalize_count hn hr hR h
  exact ⟨K,hp,fam,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using l⟩

end Graphs
end RootedBallCounts
