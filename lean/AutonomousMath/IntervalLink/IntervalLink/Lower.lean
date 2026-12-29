import IntervalLink.Force
import IntervalLink.Tally
import IntervalLink.ShiftsScale
import IntervalLink.Repeat
import Mathlib.Data.Nat.Log

/-! # The extra log log factor at and below two, for every sufficiently large size -/
namespace IntervalLink
open Word

theorem parameters {b : ℕ} (hb : 3*16^4 ≤ b) :
    ∃ L d : ℕ, d = 16^(L+3) ∧ 3*d ≤ b ∧ b ≤ 48*d ∧ Nat.log 2 b ≤ 22*L := by
  let j := Nat.log 16 (b/3)
  have hj : 4 ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
  let L := j-3
  have hL : L + 3 = j := by omega
  have t : b/3 < 16^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨L,16^j,by rw [hL],?_,?_,?_⟩
  · have k : 16^j ≤ b/3 := Nat.pow_log_le_self _ (by omega)
    omega
  · rw [pow_succ] at t
    omega
  · have e : b < 2^(4*(j+1)+2) := by
      rw [pow_add, pow_mul]
      change b < 16^(j+1)*4
      omega
    have r := Nat.log_lt_of_lt_pow (by omega) e
    omega

theorem hits_at_two {n : ℕ} (hn : 3*16^4 ≤ Nat.log 2 n) :
    ∃ D : Fin n → Fin n → ℝ, Metric D ∧ ∀ q : ℝ, q ≤ 2 →
      ∀ E, Hits D E q → n * Nat.log 2 n * Nat.log 2 (Nat.log 2 n) ≤ 33792 * E.card := by
  obtain ⟨L,d,hd,hdn,hb,hl⟩ := parameters hn
  obtain ⟨M,hM,hm,a,ha,ind⟩ := shifts d (4^(L+2))
  have hd' : 0 < d := by rw [hd]; positivity
  have m0 : 0 < Fintype.card (Word L d M) := by rw [Word.card]; positivity
  have mn : Fintype.card (Word L d M) ≤ n := by
    rw [Word.card]
    have hn0 : n ≠ 0 := by
      intro he
      simp [he] at hn
    exact (shifts_size hd rfl hm).trans (Nat.pow_le_of_le_log hn0 hdn)
  let e := Fintype.orderIsoFinOfCardEq (Word L d M) rfl
  have hc : 0 < (cap L d : ℝ) := by
    exact_mod_cast (show 0 < cap L d from Nat.mul_pos (Nat.pow_pos (by decide)) base_pos)
  have hr (x y : Word L d M) : rho a x y ≤ (cap L d : ℝ) := by
    unfold rho Word.dist
    exact_mod_cast (show cost (cap L d) price a x y ≤ cap L d from cost_le (.inl le_rfl))
  have mc := Repeat.copied_metric (n := n) e m0 (rho a) _ (rho_metric a) hc hr
  refine ⟨_,mc,fun q hq E hE => ?_⟩
  have hits : Hits (Repeat.copied e m0 (rho a) (cap L d)) E 2 := fun x y f =>
    hE x y ⟨f.1,fun G he => f.2 G (he.mono mc hq)⟩
  have b := Repeat.bound e m0 (rho a) _ (rho_metric a) E (by norm_num : (1:ℝ) ≤ 2) hits (L*d) (by
    intro F hF
    rw [← mul_assoc]
    exact tally a ha F (fun x y m => hF x y (move_forced ind m))) mn
  calc
    _ ≤ n * (48*d) * (22*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hl
    _ = 1056 * (n * (L*d)) := by ring
    _ ≤ 1056 * (32 * E.card) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

theorem lower_at_two {n : ℕ} (hn : 3*16^4 ≤ Nat.log 2 n) :
    ∃ D : Fin n → Fin n → ℝ, Metric D ∧ ∀ q : ℝ, q ≤ 2 →
      ∀ E, Serves D E q → n * Nat.log 2 n * Nat.log 2 (Nat.log 2 n) ≤ 33792 * E.card := by
  obtain ⟨D,hd,h⟩ := hits_at_two hn
  exact ⟨D,hd,fun q hq E he => h q hq E he.hits⟩

end IntervalLink
