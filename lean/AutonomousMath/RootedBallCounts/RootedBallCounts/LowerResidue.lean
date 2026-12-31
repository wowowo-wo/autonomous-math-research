import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log

/-! Choosing the number of bipartite blocks and the length of the
chain of cliques under the sole parity condition on a regular graph. -/

namespace RootedBallCounts.Estimate

variable {m n d R : ℕ}

theorem residue (hd : 3 ≤ d) (hn : 8*d*(d+1) ≤ n) (he : 2 ∣ n*d) :
    ∃ m k : ℕ, m*(2*d)+(k+1)*(d+1) = n ∧ m ≤ n ∧ n ≤ 4*d*m := by
  let x := n*(d+1) % (2*d) + 2*d
  have hx : x ≡ n*(d+1) [MOD 2*d] :=
    Nat.add_modEq_right.trans (Nat.mod_modEq _ _)
  have hh : n*(d+1)*(d+1) ≡ n [MOD 2*d] := by
    obtain ⟨z,hz⟩ := he
    have h : n*(d+1)*(d+1) = (2*d)*(z+n)+n := by
      calc
        _ = (n*d)*d + (2*d)*n + n := by grind
        _ = _ := by rw [hz]; grind
    rw [h]
    exact Nat.modulus_mul_add_modEq_iff.mpr (.refl _)
  have hw := (hx.mul_right (d+1)).trans hh
  obtain ⟨m,hm⟩ := hw.dvd'
  have h₁ : 1 ≤ x := by unfold x; omega
  have h₂ : x ≤ 4*d := by
    have := Nat.mod_lt (n*(d+1)) (by omega : 0 < 2*d)
    unfold x
    omega
  have h₃ : 2*(x*(d+1)) ≤ n := by
    calc
      _ ≤ 2*(4*d*(d+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂)
      _ = 8*d*(d+1) := by rw [← Nat.mul_assoc,← Nat.mul_assoc]
      _ ≤ n := hn
  have hm₀ := Nat.le_mul_of_pos_left m (by omega : 0 < 2*d)
  refine ⟨m,x-1,?_,by omega,?_⟩
  · rw [Nat.sub_add_cancel h₁,Nat.mul_comm m]
    omega
  · rw [show 4*d*m = 2*(2*d*m) by rw [← Nat.mul_assoc,← Nat.mul_assoc]]
    omega

theorem scales (hd : 3 ≤ d) (hm : n ≤ 4*d*m)
    (hn : 4*d*2^20 ≤ n) (hr : 768*d*R ≤ n) (hr' : 1 ≤ R) :
    2^20 ≤ m ∧ 32*(2*R+4) ≤ m := by
  have hp : 0 < 4*d := by omega
  refine ⟨Nat.le_of_mul_le_mul_left (hn.trans hm) hp, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 4*d*(192*R) := Nat.mul_le_mul_left _ (by omega)
    _ = 768*d*R := by
      calc
        _ = (4*192)*d*R := by ac_rfl
        _ = _ := rfl
    _ ≤ _ := hr.trans hm

theorem log_bound {x y c : ℕ} (hx : 0 < x) (h : x < c * (y+1)) :
    Nat.log 2 x ≤ c + Nat.log 2 y := by
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow hx.ne'
  rw [Nat.succ_eq_add_one,Nat.add_assoc,Nat.pow_add]
  exact h.trans_le (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) y))

theorem compare_logs (hd : 3 ≤ d) (hm : n ≤ 4*d*m) (hr : 1 ≤ R) (hR : 768*d*R ≤ n) :
    Nat.log 2 n ≤ 4*d + Nat.log 2 m ∧
      Nat.log 2 (n/R) ≤ 24*d + Nat.log 2 (m/(2*R+4)) := by
  have hp := Nat.mul_le_mul_right R (by omega : 1 ≤ 768*d)
  have hn : R ≤ n := by omega
  constructor
  · exact log_bound (by omega) (by rw [Nat.mul_add]; omega)
  · apply log_bound ((Nat.le_div_iff_mul_le hr).mpr (by simpa using hn) : 1 ≤ n/R)
    refine Nat.lt_of_mul_lt_mul_right (show n/R*R < 24*d*(m/(2*R+4)+1)*R from ?_)
    have hu := Nat.lt_mul_div_succ m (by omega : 0 < 2*R+4)
    let q := m/(2*R+4)+1
    calc
      _ ≤ n := Nat.div_mul_le_self _ _
      _ ≤ 4*d*m := hm
      _ < 4*d*((2*R+4)*q) := Nat.mul_lt_mul_of_pos_left hu (by omega)
      _ ≤ 4*d*((6*R)*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q (by omega))
      _ = 24*d*q*R := by
        calc
          _ = (4*6)*d*q*R := by ac_rfl
          _ = _ := rfl

end RootedBallCounts.Estimate
