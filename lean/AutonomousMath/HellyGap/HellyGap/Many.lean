import HellyGap.ManyLower
import HellyGap.ManyUpper
import Mathlib.Data.Nat.Log

/-! # The many-ball separation

For each even `k ≥ 2`, the graph of the exponential budget has error two
for equal radii and for one smaller radius (`equal`, `smaller`). The family
in `hard` with one larger radius needs error `k/2`. The same coordinate
estimate used for finite families bounds the unrestricted gap to within
one unit of this lower bound.
-/

namespace HellyGap.Many

variable {k : ℕ}

/-- The integer form of the rounded half-logarithm bound. -/
theorem few_log (hk : 2 ≤ k) {I : Type} [Fintype I] (x : I → Vertex k) (r : I → ℕ)
    (h : ∀ i j, (graph k).dist (x i) (x j) ≤ r i + r j) :
    ∃ y, ∀ i, (graph k).dist (x i) y ≤ r i + (Nat.clog 4 (Fintype.card I) + 1) :=
  few hk (Nat.le_pow_clog (by decide) _) x r h

/-- Exact threshold for the one-exception test at the displayed radii. -/
theorem larger (hk : 2 ≤ k) (he : Even k) (h : ℕ) :
    ExceptionalAt (graph k) (L k + k/2) (k/2) h ↔ k/2 ≤ h := by
  constructor
  · intro H
    obtain ⟨x,z,pair,near,force⟩ := hard hk he
    obtain ⟨y,hy,hz⟩ := H x z pair near
    exact force h y hy hz
  · intro hh I x z hxx hxz
    by_cases hi : Nonempty I
    · obtain ⟨i⟩ := hi
      refine ⟨x i, fun j => (hxx j i).trans (by omega), ?_⟩
      rw [SimpleGraph.dist_comm]
      exact (hxz i).trans (by omega)
    · exact ⟨z, fun i => (hi ⟨i⟩).elim, by simp⟩

/-- Equal-radius and unrestricted gaps on the same finite connected graph. -/
theorem gaps (hk : 2 ≤ k) (he : Even k) :
    equalGap (graph k) ≤ 2 ∧ k/2 ≤ exceptionalGap (graph k) ∧
    exceptionalGap (graph k) ≤ hellyGap (graph k) ∧ hellyGap (graph k) ≤ k/2 + 1 := by
  have hg := connected hk
  refine ⟨equalGap_le (equal hk), (larger hk he _).mp (@exceptionalGap_spec _ _ _ hg _ _),
    (helly_gap_bounds hg).1, hellyGap_le (all_radii hk ?_)⟩
  obtain ⟨m,hm⟩ := he
  unfold N
  conv => lhs; rw [show k = 2 * (k/2) by omega, Nat.pow_mul]

end HellyGap.Many
