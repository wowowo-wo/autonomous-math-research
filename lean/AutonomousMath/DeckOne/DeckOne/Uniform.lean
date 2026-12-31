import DeckOne.Loss

/-! The explicit error becomes arbitrarily small on the logarithmic scale,
uniformly in the degree bound. We compare integer powers instead of logs. -/
namespace DeckOne

variable {n d m k a h j : ℕ}

private theorem bits_small (hn : 2^20 ≤ n) : (Nat.log 2 n + 1)^4 ≤ n := by
  have l : 20 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hn
  have b (i : ℕ) (hi : 20 ≤ i) : (i+1)^4 ≤ 2^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      have x : 8*(i+2) ≤ 9*(i+1) := by omega
      have y := Nat.pow_le_pow_left x 4
      rw [mul_pow,mul_pow] at y
      rw [pow_succ 2 i]
      change (i+2)^4 ≤ _
      have z : 0 ≤ (i+1)^4 := Nat.zero_le _
      norm_num only [Nat.reducePow] at y
      omega
  exact (b _ l).trans (Nat.pow_log_le_self _ (by omega))

private theorem dominate (hn : 2^20 ≤ n) (large : (18*a*h)^4 ≤ n) :
    9*a*h*(Nat.log 2 n + 1)*(n.sqrt+1) ≤ n := by
  have h₁ : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have h₂ : n.sqrt^4 ≤ n^2 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul,pow_two n.sqrt]
    exact Nat.pow_le_pow_left (Nat.sqrt_le n) 2
  calc
    _ ≤ 9*a*h*(Nat.log 2 n+1)*(2*n.sqrt) := Nat.mul_le_mul_left _ (by omega)
    _ = 18*a*h*(Nat.log 2 n+1)*n.sqrt := by ring
    _ ≤ n := by
      apply (Nat.pow_le_pow_iff_left (n := 4) (by decide)).mp
      rw [mul_pow,mul_pow]
      apply (Nat.mul_le_mul (Nat.mul_le_mul large (bits_small hn)) h₂).trans
      exact le_of_eq (by ring)

/-- A threshold depending only on the desired accuracy. -/
def cutoff (j : ℕ) := max (2^20) ((18*2^(7200*j)*(300*j))^4)

theorem loss_power (hn : cutoff j ≤ n) (hm : n/2 = m) (hd : 3 ≤ d) (le : d ≤ n)
    (hk : k = min (d-2) (m/2)) : (loss n d)^j ≤ base m k := by
  obtain ⟨big,large⟩ := max_le_iff.mp hn
  have small : n ≤ 3*m := by omega
  have twice : 2*k ≤ m := by omega
  let a := 2^(7200*j)
  have ap : 1 ≤ a := Nat.pow_pos (by decide)
  by_cases h : a*k ≤ m
  · have dc : d ≤ 8*k := by omega
    apply (Nat.pow_le_pow_left (min_le_left _ _) j).trans
    apply le_trans _ (Nat.pow_le_pow_left (choose_floor ap h) m)
    unfold a
    rw [← pow_mul,← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ 300*(3*m)*(8*k)*j := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ small) dc)
      _ = _ := by ring
  · have cut : 9*a*(300*j)*(Nat.log 2 n+1)*(n.sqrt+1) ≤ n := dominate big large
    let c := 300*j*(Nat.log 2 n+1)*(n.sqrt+1)
    have v : 3*(a*(3*c)) ≤ 3*m := by
      apply le_trans _ (cut.trans small)
      exact le_of_eq (by unfold c; ring)
    have z : 3*c ≤ k := Nat.le_of_mul_le_mul_left (a := 3*c) (b := k)
      (by omega) ap
    apply (Nat.pow_le_pow_left (min_le_right _ _) j).trans
    apply le_trans _ (Nat.pow_le_pow_left (choose_floor (by decide : 1 ≤ 2) twice) m)
    have bw : n ≤ 2^(Nat.log 2 n+1) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    rw [← pow_mul,← pow_mul]
    apply (Nat.pow_le_pow_left bw _).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ = n*c := by unfold c; ring
      _ ≤ (3*m)*c := Nat.mul_le_mul_right _ small
      _ = 3*c*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ z

theorem base_positive (hk : k ≤ m/2) : 0 < base m k :=
  Nat.pow_pos (Nat.choose_pos (by omega))

theorem squeeze_lower {K : ℕ} (bp : 0 < base m k)
    (h : base m k ≤ K*loss n d) (e : (loss n d)^(j+1) ≤ base m k) :
    (base m k)^j ≤ K^(j+1) := by
  apply Nat.le_of_mul_le_mul_right _ bp
  rw [← pow_succ]
  apply (Nat.pow_le_pow_left h _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ e

theorem squeeze_upper {K : ℕ} (h : K ≤ base m k*loss n d)
    (e : (loss n d)^j ≤ base m k) : K^j ≤ (base m k)^(j+1) := by
  apply (Nat.pow_le_pow_left h _).trans
  rw [mul_pow,pow_succ]
  exact Nat.mul_le_mul_left _ e

end DeckOne
