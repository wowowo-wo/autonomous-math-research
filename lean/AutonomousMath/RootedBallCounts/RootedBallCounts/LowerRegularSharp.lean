import RootedBallCounts.LowerChainFamily
import RootedBallCounts.LowerResidue
import RootedBallCounts.LowerSharp

namespace RootedBallCounts

theorem regular_lower {n R d : ℕ} (hd : 3 ≤ d) (hn : 8*d*(d+1) ≤ n)
    (hb : 4*d*2^20 ≤ n) (he : 2 ∣ n*d) (hr : 1 ≤ R) (hs : 768*d*R ≤ n) :
    ∃ m K, m ≤ n ∧ n ≤ 4*d*m ∧ RegularFamily n R d K ∧
      m*(Nat.log 2 m + (Nat.log 2 (m/(2*R+4)))^2) ≤
        2^20*((2*R+4)+Nat.log 2 (m/(2*R+4)))*Nat.log 2 K := by
  obtain ⟨m,k,hsize,hm,hm'⟩ := Estimate.residue hd hn he
  obtain ⟨hm₁,hm₂⟩ := Estimate.scales hd hm' hb hs hr
  obtain ⟨K,hg,hk⟩ := uniform_subcubic_lower hm₁ (by omega : 1 ≤ 2*R+4) hm₂
  have hp : 0 < K := by
    by_contra h
    have := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ m)
    have h₀ : K = 0 := by omega
    rw [h₀,Nat.log_zero_right,Nat.mul_zero] at hk
    exact (Nat.not_lt_of_ge hk) (Nat.mul_pos (by omega) (by omega))
  refine ⟨m,K,hm,hm',?_,hk⟩
  rw [← hsize]
  exact regular_conversion hd hp k hg

end RootedBallCounts

namespace RootedBallCounts

/-- The lower bound at every sufficiently large admissible order, with the
input order eliminated and an explicit constant depending only on degree. -/
theorem uniform_regular_lower {n R d : ℕ} (hd : 3 ≤ d) (hn : 8*d*(d+1) ≤ n)
    (hb : 4*d*2^20 ≤ n) (he : 2 ∣ n*d) (hr : 1 ≤ R) (hs : 768*d*R ≤ n) :
    ∃ K, RegularFamily n R d K ∧ n*(Nat.log 2 n + (Nat.log 2 (n/R))^2) ≤
      (4*d*(24*d+1)^2*2^20*6)*(R+Nat.log 2 (n/R))*Nat.log 2 K := by
  obtain ⟨m,K,hm,hm',hg,hcount⟩ := regular_lower hd hn hb he hr hs
  obtain ⟨ha,hb'⟩ := Estimate.scales hd hm' hb hs hr
  obtain ⟨hl,hk⟩ := Estimate.compare_logs hd hm' hr hs
  let l := Nat.log 2 m
  let k := Nat.log 2 (m/(2*R+4))
  let c := 24*d+1
  have hlp : 0 < l := Nat.log_pos (by decide) (by omega)
  have hkp : 0 < k := Nat.log_pos (by decide)
    ((Nat.le_div_iff_mul_le (by omega : 0 < 2*R+4)).mpr (by omega))
  have h₁ : Nat.log 2 n ≤ c^2*l := by
    have h₂ : c ≤ c^2 := by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_left c (by unfold c; omega)
    apply le_trans _ (Nat.mul_le_mul_right _ h₂)
    unfold c
    rw [Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right (24*d) hlp
    unfold l at *
    omega
  have h₂ : Nat.log 2 (n/R) ≤ c*k := by
    unfold c
    rw [Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right (24*d) hkp
    unfold k at *
    omega
  have h₃ : k ≤ Nat.log 2 (n/R) := by
    apply Nat.log_mono_right
    exact (Nat.div_le_div_right hm).trans (Nat.div_le_div_left (by omega) hr)
  refine ⟨K,hg,?_⟩
  calc
    _ ≤ (4*d*m)*(c^2*(l+k^2)) := by
      rw [Nat.mul_add (c^2),← Nat.mul_pow]
      exact Nat.mul_le_mul hm' (Nat.add_le_add h₁ (Nat.pow_le_pow_left h₂ _))
    _ = 4*d*c^2*(m*(l+k^2)) := by ac_rfl
    _ ≤ 4*d*c^2*(2^20*((2*R+4)+k)*Nat.log 2 K) := Nat.mul_le_mul_left _ hcount
    _ ≤ 4*d*c^2*(2^20*(6*(R+Nat.log 2 (n/R)))*Nat.log 2 K) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by change _ = (4*d*c^2*2^20*6)*(R+Nat.log 2 (n/R))*Nat.log 2 K; ac_rfl

end RootedBallCounts
