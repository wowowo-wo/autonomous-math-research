import RootedBallCounts.LowerCoreCount
import RootedBallCounts.LowerFactorial

/-! The large-girth contribution to the uniform lower bound. -/

namespace RootedBallCounts
open Core

namespace Estimate
variable {k u R W B M n J : ℕ}

theorem sheets (hu : 2 ≤ u) (hk : 128*u ≤ k)
    (hb : B ≤ (4^(u+1)+1)^9) (hw : W ≤ 7*R) (hn : 2^k*R ≤ n) :
    2^(64*u) * (B*W) ≤ n := by
  have hbp := hb.trans (base_cost hu)
  calc
    _ ≤ 2^(64*u)*(2^(32*u)*(2^3*R)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul hbp (hw.trans (Nat.mul_le_mul_right _ (by decide))))
    _ = (2^(64*u)*2^(32*u)*2^3)*R := by ac_rfl
    _ ≤ _ := by
      rw [← Nat.pow_add,← Nat.pow_add]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hn

theorem rate (h₀ : n ≤ 2*M*W) (hk : k ≤ 256*u) (hw : W*u ≤ 4*(R+k))
    (hj : u*M ≤ J) : n*k^2 ≤ 524288*(R+k)*J := by
  calc
    _ ≤ (2*M*W)*(256*u)^2 := Nat.mul_le_mul h₀ (Nat.pow_le_pow_left hk _)
    _ = (2*256*256)*(W*u)*(u*M) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ (2*256*256)*(4*(R+k))*J := Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) hj
    _ = _ := by rw [← Nat.mul_assoc (2*256*256) 4]

end Estimate

/-- R is positive and k is any integer at least 256 with 2^k R ≤ n. -/
theorem large_girth_lower {n R k : ℕ} (hr : 1 ≤ R) (hk : 256 ≤ k) (hn : 2^k*R ≤ n) :
    ∃ K, SubcubicFamily n R K ∧ n*k^2 ≤ 524288*(R+k)*Nat.log 2 K := by
  let u := k/128
  let h := R/u
  let W := 3*(h+1)+1
  have hu : 2 ≤ u := by unfold u; omega
  have h₁ : 128*u ≤ k := by unfold u; omega
  have h₂ : k ≤ 256*u := by unfold u; omega
  have h₃ : h ≤ R := Nat.div_le_self R u
  have hw : W ≤ 7*R := by unfold W; omega
  have hw' : W*u ≤ 4*(R+k) := by
    have hmul : h*u ≤ R := Nat.div_mul_le_self _ _
    unfold W
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul]
    omega
  have hs : 2*R+1 ≤ span h*u := by
    have ht : R < u*(h+1) := Nat.lt_mul_div_succ _ (by omega)
    rw [Nat.mul_comm] at ht
    unfold span
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  obtain ⟨B,d,hb,hb',hd,produce⟩ := lifted_families u
  let m := n / (B*W)
  have hw₀ : 0 < W := by unfold W; omega
  have hpos : 0 < B*W := Nat.mul_pos (by omega) hw₀
  have hm : 2^(64*u) ≤ m := (Nat.le_div_iff_mul_le hpos).mpr
    (Estimate.sheets hu h₁ hb' hw hn)
  have hm' : 1 ≤ m := (Nat.pow_pos (by decide : 0 < 2)).trans_le hm
  have hsize : B*m*W ≤ n :=
    (show B*m*W = m*(B*W) by ac_rfl).trans_le (Nat.div_mul_le_self _ _)
  have hsize' : n ≤ 2*(B*m)*W := by
    calc
      n ≤ B*W*(m+1) := (Nat.lt_mul_div_succ n hpos).le
      _ ≤ B*W*(2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  obtain ⟨K,hg,hc⟩ := produce m h n R hm' hs hsize
  have hj := Estimate.count_log (by omega : 1 ≤ u) hm hd hc
  exact ⟨K,hg,Estimate.rate hsize' h₂ hw' hj⟩

end RootedBallCounts
