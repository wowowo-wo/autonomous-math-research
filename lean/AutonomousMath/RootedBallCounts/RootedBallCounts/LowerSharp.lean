import RootedBallCounts.LowerRate

/-! The uniform order of the connected subcubic lower bound, in integer logs. -/

namespace RootedBallCounts
open SimpleGraph Caterpillar

private theorem deck_symm {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} {R : ℕ}
    (h : SameGraphDeck R G H) : SameGraphDeck R H G := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,fun y => ?_⟩
  have h : Patch.Match R G H (e.symm y) (e (e.symm y)) := he _
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

namespace Estimate
variable {n R K W : ℕ}

theorem log_split (hn : 0 < n) (hr : 1 ≤ R) :
    Nat.log 2 n ≤ R + Nat.log 2 (n/R) := by
  have h : n < 2^(R + Nat.log 2 (n/R) + 1) := by
    rw [Nat.add_assoc,Nat.pow_add]
    exact (Nat.lt_mul_div_succ n hr).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/R)))
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hn.ne' h)

theorem tree_logs (hn : 2 ≤ n) (hk : n^n ≤ K^W) :
    n * Nat.log 2 n ≤ 2*W*Nat.log 2 K := by
  have hK : 2 ≤ K := by
    by_contra h
    have hh := hk.trans (Nat.pow_le_pow_left (by omega : K ≤ 1) W)
    have hx : n^1 ≤ n^n := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_one] at hx
    rw [one_pow] at hh
    omega
  have hp : 0 < Nat.log 2 K := Nat.log_pos (by decide) hK
  have hb : 2^(n * Nat.log 2 n) ≤ 2^((Nat.log 2 K+1)*W) := by
    rw [Nat.mul_comm n,Nat.pow_mul,Nat.pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : n ≠ 0)) n).trans
      (hk.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le W))
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb).trans
    ((Nat.mul_le_mul_right W (show Nat.log 2 K+1 ≤ 2*Nat.log 2 K by omega)).trans_eq
      (by ac_rfl))

end Estimate

/-- The family of trees alone accounts for the term proportional to log n. -/
theorem tree_contribution {n R : ℕ} (hn : 2^20 ≤ n) (hr : 1 ≤ R) (hR : 32*R ≤ n) :
    ∃ K, SubcubicFamily n R K ∧
      n * Nat.log 2 n ≤ 416*(R+Nat.log 2 (n/R))*Nat.log 2 K := by
  obtain ⟨K,T,hk,ht,hd,⟨i,he⟩,hi⟩ := uniform_tree_lower hn hr hR
  refine ⟨K,⟨T,fun j => (ht j).connected,hd,
    fun j l => (deck_symm (he j)).trans (he l),hi⟩,?_⟩
  have h := Estimate.log_split (by omega : 0 < n) hr
  exact (Estimate.tree_logs (by omega : 2 ≤ n) hk).trans
    (Nat.mul_le_mul_right _ (by omega))

/-- For k = floor(log₂(n/R)), there are K pairwise nonisomorphic connected
subcubic graphs on n vertices sharing the rooted induced R-deck, with

  n (floor(log₂ n) + k²) ≤ 2²⁰ (R+k) floor(log₂ K).

There is no assumption on the existence or count of auxiliary graphs. -/
theorem uniform_subcubic_lower {n R : ℕ} (hn : 2^20 ≤ n) (hr : 1 ≤ R) (hR : 32*R ≤ n) :
    ∃ K, SubcubicFamily n R K ∧
      n*(Nat.log 2 n + (Nat.log 2 (n/R))^2) ≤
        2^20*(R+Nat.log 2 (n/R))*Nat.log 2 K := by
  let k := Nat.log 2 (n/R)
  let l := Nat.log 2 n
  have hk : k ≤ l := Nat.log_mono_right (Nat.div_le_self _ _)
  obtain ⟨X,hx,ht⟩ := tree_contribution hn hr hR
  change n*l ≤ 416*(R+k)*Nat.log 2 X at ht
  by_cases h : 256 ≤ k
  · have hh : 2^k*R ≤ n := by
      have hd : 32 ≤ n/R := (Nat.le_div_iff_mul_le hr).mpr hR
      exact (Nat.mul_le_mul_right R (Nat.pow_log_le_self 2 (by omega : n/R ≠ 0))).trans
        (Nat.div_mul_le_self _ _)
    obtain ⟨Y,hy,hg⟩ := large_girth_lower hr h hh
    have combine (K : ℕ) (h₁ : Nat.log 2 X ≤ Nat.log 2 K) (h₂ : Nat.log 2 Y ≤ Nat.log 2 K) :
        n*(l+k^2) ≤ 2^20*(R+k)*Nat.log 2 K := by
      rw [Nat.mul_add]
      have ha := ht.trans (Nat.mul_le_mul_left _ h₁)
      have hb := hg.trans (Nat.mul_le_mul_left _ h₂)
      rw [Nat.mul_assoc 416] at ha
      rw [Nat.mul_assoc 524288] at hb
      rw [Nat.mul_assoc (2^20)]
      omega
    rcases le_total (Nat.log 2 X) (Nat.log 2 Y) with e|e
    · exact ⟨Y,hy,combine Y e le_rfl⟩
    · exact ⟨X,hx,combine X le_rfl e⟩
  · refine ⟨X,hx,?_⟩
    have hb : k^2 ≤ 255*l := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (by omega) hk
    change n*(l+k^2) ≤ 2^20*(R+k)*Nat.log 2 X
    have h₁ : n*(l+k^2) ≤ 256*(n*l) := by
      rw [← Nat.mul_assoc,Nat.mul_comm 256 n,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_assoc 416] at ht
    rw [Nat.mul_assoc (2^20)]
    omega

end RootedBallCounts
