import Bic.Matching

/-! # A pair of intervals with a separately convex cross-distance

The intervals have length `N^3`. Their separation at time `t` is a parabola of height
`N^2 / 4`. Adding a quadratic term off the diagonal makes the distance to the opposite
arm separately convex. The two copies of each endpoint have distance zero.
-/
noncomputable section
open Set
namespace Bic.Rank.Twin

variable {N s t u : ℝ}

def height (N t : ℝ) : ℝ := t * (N^3 - t) / N^4

def quad (N s t : ℝ) : ℝ := height N t + (s - t)^2 / N^4

def cross (N s t : ℝ) : ℝ := max |s - t| (quad N s t)

lemma pos (hN : 4 ≤ N) : 0 < N := by linarith

lemma scale (hN : 4 ≤ N) : 2 * N^3 ≤ N^4 := by
  rw [show N^4 = N * N^3 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_pos (pos hN) _).le

lemma height_nonneg (hN : 4 ≤ N) (ht : t ∈ Icc 0 (N^3)) : 0 ≤ height N t :=
  div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (pow_pos (pos hN) _).le

private lemma slope (hN : 4 ≤ N) {A : ℝ} (hA : |A| ≤ 2 * N^3) (w : ℝ) :
    |w * A / N^4| ≤ |w| := by
  have h₄ := pow_pos (pos hN) 4
  rw [abs_div, abs_of_pos h₄, abs_mul, div_le_iff₀ h₄]
  exact mul_le_mul_of_nonneg_left (hA.trans (scale hN)) (abs_nonneg _)

lemma height_lip (hN : 4 ≤ N) (hs : s ∈ Icc 0 (N^3)) (ht : t ∈ Icc 0 (N^3)) :
    |height N s - height N t| ≤ |s - t| := by
  rw [show height N s - height N t = (s - t) * (N^3 - s - t) / N^4 by
    unfold height; ring]
  apply slope hN
  exact abs_le.mpr ⟨by linarith [hs.2, ht.2, hs.1], by linarith [hs.1, ht.1, hs.2]⟩

private lemma cross_left (hN : 4 ≤ N) (hs : s ∈ Icc 0 (N^3)) (hu : u ∈ Icc 0 (N^3))
    (ht : t ∈ Icc 0 (N^3)) : cross N s t ≤ |s - u| + cross N u t := by
  have h : |quad N s t - quad N u t| ≤ |s - u| := by
    rw [show quad N s t - quad N u t = (s - u) * (s + u - 2*t) / N^4 by
      unfold quad; ring]
    apply slope hN
    exact abs_le.mpr ⟨by linarith [hs.1, hu.1, ht.2], by linarith [hs.2, hu.2, ht.1]⟩
  exact max_le ((abs_sub_le s u t).trans (add_le_add le_rfl (le_max_left _ _)))
    ((sub_le_iff_le_add.mp (abs_le.mp h).2).trans (add_le_add le_rfl (le_max_right _ _)))

private lemma cross_right (hN : 4 ≤ N) (hs : s ∈ Icc 0 (N^3)) (u t : ℝ) :
    cross N s t ≤ cross N s u + |u - t| := by
  have h : |quad N s t - quad N s u| ≤ |u - t| := by
    rw [show quad N s t - quad N s u = (u - t) * (2*s - N^3) / N^4 by
      unfold quad height; ring]
    apply slope hN
    exact abs_le.mpr ⟨by linarith [hs.1, hs.2], by linarith [hs.2, hs.1]⟩
  refine max_le ((abs_sub_le s u t).trans (add_le_add (le_max_left _ _) le_rfl)) ?_
  rw [add_comm]
  exact (sub_le_iff_le_add.mp (abs_le.mp h).2).trans (add_le_add le_rfl (le_max_right _ _))

/-- Two copies of the interval, retaining both representatives at each endpoint. -/
structure Space (hN : 4 ≤ N) where
  side : Bool
  time : ℝ
  mem : time ∈ Icc 0 (N^3)

variable {hN : 4 ≤ N}

def d (N : ℝ) : Bool → Bool → ℝ → ℝ → ℝ
  | false, true, s, t => cross N s t
  | true, false, s, t => cross N t s
  | false, false, s, t => |s - t|
  | true, true, s, t => |s - t|

lemma d_self (i : Bool) (s t : ℝ) : d N i i s t = |s - t| := by cases i <;> rfl

private lemma d_comm (i j : Bool) (s t : ℝ) : d N i j s t = d N j i t s := by
  cases i <;> cases j <;> first | rfl | exact abs_sub_comm _ _

private lemma d_triangle (hN : 4 ≤ N) (i j k : Bool) (hs : s ∈ Icc 0 (N^3))
    (hu : u ∈ Icc 0 (N^3)) (ht : t ∈ Icc 0 (N^3)) :
    d N i k s t ≤ d N i j s u + d N j k u t := by
  cases i <;> cases j <;> cases k <;> simp only [d]
  · exact abs_sub_le s u t
  · exact cross_left hN hs hu ht
  · exact (abs_sub_le s u t).trans (add_le_add (le_max_left _ _)
      ((abs_sub_comm u t).le.trans (le_max_left _ _)))
  · exact cross_right hN hs u t
  · rw [add_comm, abs_sub_comm u t]
    exact cross_left hN ht hu hs
  · exact (abs_sub_le s u t).trans (add_le_add
      ((abs_sub_comm s u).le.trans (le_max_left _ _)) (le_max_left _ _))
  · rw [add_comm, abs_sub_comm s u]
    exact cross_right hN ht u s
  · exact abs_sub_le s u t

instance : PseudoMetricSpace (Space hN) where
  dist p q := d N p.side q.side p.time q.time
  dist_self p := by rw [d_self, sub_self, abs_zero]
  dist_comm p q := d_comm _ _ _ _
  dist_triangle p q r := d_triangle hN _ _ _ p.mem q.mem r.mem

lemma dist_def (p q : Space hN) :
    dist p q = d N p.side q.side p.time q.time := rfl

end Bic.Rank.Twin
