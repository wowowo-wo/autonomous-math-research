import RootedBallCounts.RealLower
import Mathlib.Order.Lattice.Nat

namespace RootedBallCounts
namespace Graphs
open SimpleGraph Real
noncomputable section
open scoped Classical

/-- Sizes of families of pairwise nonisomorphic connected graphs with one
deck, at fixed order, radius, and degree bound. -/
def sizes (n R Δ : ℕ) : Set ℕ :=
  {K | ∃ E : Fin K → SimpleGraph (Fin n), (∀ i, (E i).Connected) ∧
    (∀ i x, (E i).degree x ≤ Δ) ∧ (∀ i j, SameDeck R (E i) (E j)) ∧
    ∀ i j, Nonempty (E i ≃g E j) → i = j}

def ambiguity (n R Δ : ℕ) := sSup (sizes n R Δ)

theorem sizes_bounded (n R Δ : ℕ) : BddAbove (sizes n R Δ) := by
  refine ⟨((n+1)^Δ)^n,?_⟩
  rintro K ⟨E,_,d,_,inj⟩
  simpa using adjacency_count E inj Δ d

def exponent (n R : ℕ) := min (n * log n) (cost n R)

/-- Two-sided bounds on the actual extremal function for all finite orders
at least 2^20, all positive integer radii up to n/32, and every degree cap
at least three. The lower constant is independent of the cap. -/
theorem sharp {n R Δ : ℕ} (hn : 2^20 ≤ n) (hr : 1 ≤ R)
    (hR : 32*R ≤ n) (hd : 3 ≤ Δ) :
    exponent n R / (18*2^20/log 2) ≤ log (ambiguity n R Δ) ∧
    log (ambiguity n R Δ) ≤ C * (1 + 2*Δ + C * exp C) * exponent n R := by
  obtain ⟨K,hK,⟨T,conn,d,decks,inj⟩,lower⟩ := sharp_lower hn hr hR
  have ok : K ∈ sizes n R Δ :=
    ⟨T,conn,fun i x => (d i x).trans hd,decks,fun i j h => h.elim (inj i j)⟩
  have le : K ≤ ambiguity n R Δ := le_csSup (sizes_bounded _ _ _) ok
  constructor
  · rw [div_le_iff₀ (by have := log_pos (by norm_num : (1:ℝ) < 2); positivity),mul_comm]
    have lp := log_le_log (Nat.cast_pos.mpr hK) (Nat.cast_le.mpr le)
    exact lower.trans (mul_le_mul_of_nonneg_left lp
      (by have := log_pos (by norm_num : (1:ℝ)<2); positivity))
  · have mem : ambiguity n R Δ ∈ sizes n R Δ :=
      Nat.sSup_mem ⟨K,ok⟩ (sizes_bounded _ _ _)
    obtain ⟨E,c,deg,fam,ne⟩ := mem
    let i : Fin (ambiguity n R Δ) := ⟨0,hK.trans_le le⟩
    have upper := bounded_degree E c ne (E i) (fam i) (by simp; omega)
      hr (by simp; omega) Δ deg
    have h : (1:ℝ) ≤ ambiguity n R Δ := by exact_mod_cast (show 1 ≤ ambiguity n R Δ from hK.trans_le le)
    simpa only [Fintype.card_fin,max_eq_right h,exponent] using upper

end
end Graphs
end RootedBallCounts
