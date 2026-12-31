import RootedBallCounts.Sharp
import RootedBallCounts.LowerRegularSharp

namespace RootedBallCounts
namespace Graphs
open SimpleGraph Real
noncomputable section
open scoped Classical

/-- Maximum number of connected d-regular graph types with one rooted deck. -/
def regularAmbiguity (n R d : ℕ) := sSup {K | RegularFamily n R d K}

def regularFactor (d : ℕ) : ℕ := 4*d*(24*d+1)^2*2^20*6

theorem regular_subset (n R d : ℕ) :
    {K | RegularFamily n R d K} ⊆ sizes n R d := by
  rintro K ⟨T,c,h,m,f⟩
  exact ⟨T,c,fun i x => (h i x).le,m,fun i j e => e.elim (f i j)⟩

/-- Two-sided logarithmic bounds for all sufficiently large admissible orders,
including the padding necessary to attain each such order. -/
theorem regular_sharp {n R d : ℕ} (hd : 3 ≤ d) (hn : 8*d*(d+1) ≤ n)
    (hb : 4*d*2^20 ≤ n) (he : 2 ∣ n*d) (hr : 1 ≤ R) (hs : 768*d*R ≤ n) :
    exponent n R / (18*regularFactor d/log 2) ≤ log (regularAmbiguity n R d) ∧
    log (regularAmbiguity n R d) ≤ C * (1 + 2*d + C * exp C) * exponent n R := by
  obtain ⟨K,fam,h⟩ := uniform_regular_lower hd hn hb he hr hs
  have hn' : 2^20 ≤ n := by omega
  have hr' : 32*R ≤ n := le_trans (Nat.mul_le_mul_right R (show 32 ≤ 768*d by omega)) hs
  obtain ⟨kp,lower⟩ := normalize_count hn' hr hr' h
  have bound := (sizes_bounded n R d).mono (regular_subset n R d)
  have mem : K ∈ {k | RegularFamily n R d k} := fam
  have low : K ≤ regularAmbiguity n R d := le_csSup bound mem
  have mid := log_le_log (Nat.cast_pos.mpr kp) (Nat.cast_le.mpr low)
  constructor
  · have a : 0 < regularFactor d := by unfold regularFactor; positivity
    rw [div_le_iff₀ (by have := log_pos (by norm_num : (1:ℝ)<2); positivity),mul_comm]
    exact lower.trans (mul_le_mul_of_nonneg_left mid
      (by have := log_pos (by norm_num : (1:ℝ)<2); positivity))
  · have high : regularAmbiguity n R d ≤ ambiguity n R d :=
      le_csSup (sizes_bounded n R d)
        (regular_subset n R d (Nat.sSup_mem ⟨K,mem⟩ bound))
    exact (log_le_log (Nat.cast_pos.mpr (kp.trans_le low))
      (Nat.cast_le.mpr high)).trans (sharp hn' hr hr' hd).2

end
end Graphs
end RootedBallCounts
