import FourBalls.GridStage

/-! # Distances in the sum grid

Distances to the four even corners and their negatives account for all
eight sign patterns. This gives a lower bound in the image. For the
upper bound, change one coordinate at a time.
-/

namespace FourBalls.Grid
noncomputable section

variable {X : Type*} [PseudoMetricSpace X] {a b c d p r : X} {s h l E F K : ℝ}

def length (l : ℝ) (i j k u v w : ℕ) : ℝ :=
  |(i:ℝ)*l-u*l| + |(j:ℝ)*l-v*l| + |(k:ℝ)*l-w*l|

structure Labels (a b c d : X) (s x y z : ℝ) (p : X) (K : ℝ) : Prop where
  da : |dist p a - (x+y+z)| ≤ K
  db : |dist p b - (2*s+x-y-z)| ≤ K
  dc : |dist p c - (2*s+y-x-z)| ≤ K
  dd : |dist p d - (2*s+z-x-y)| ≤ K

theorem labels {x y z : ℝ} (lower : 6*s - 16*h ≤ sumDist a b c d p)
    (hit : Meets a b c d (x+y+z) (2*s+x-y-z) (2*s+y-x-z) (2*s+z-x-y) p F)
    (up : F ≤ K) (down : 16*h + 3*F ≤ K) :
    Labels a b c d s x y z p K := by
  obtain ⟨ha,hb,hc,hd⟩ := hit
  unfold sumDist at lower
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private theorem sign {x y z u v w : ℝ}
    (ha : |(x+y+z) - (u+v+w)| ≤ K)
    (hb : |(2*s+x-y-z) - (2*s+u-v-w)| ≤ K)
    (hc : |(2*s+y-x-z) - (2*s+v-u-w)| ≤ K)
    (hd : |(2*s+z-x-y) - (2*s+w-u-v)| ≤ K) :
    |x-u| + |y-v| + |z-w| ≤ K := by
  rw [abs_le] at ha hb hc hd
  rcases abs_choice (x-u) with hx | hx <;>
    rcases abs_choice (y-v) with hy | hy <;>
    rcases abs_choice (z-w) with hz | hz <;>
    rw [hx,hy,hz] <;> linarith

private theorem terminal {x u : ℝ} (hp : |dist p a - x| ≤ K)
    (hr : |dist r a - u| ≤ K) : |x-u| ≤ dist p r + 2*K := by
  rw [abs_le] at hp hr ⊢
  have l := dist_triangle r p a
  rw [dist_comm r p] at l
  constructor <;> linarith [dist_triangle p r a]

theorem Labels.lower {x y z u v w : ℝ} (h₁ : Labels a b c d s x y z p K)
    (h₂ : Labels a b c d s u v w r K) :
    |x-u| + |y-v| + |z-w| ≤ dist p r + 2*K :=
  sign (terminal h₁.da h₂.da) (terminal h₁.db h₂.db)
    (terminal h₁.dc h₂.dc) (terminal h₁.dd h₂.dd)

variable {q : ℕ}

private theorem forward (f : ℕ → X) (step : ∀ t, t ≤ q → 0 < t → dist (f t) (f (t-1)) ≤ K)
    {i j : ℕ} (ij : i ≤ j) (hj : j ≤ q) :
    dist (f i) (f j) ≤ ((j:ℝ) - i) * K := by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have s := step (j+1) hj (Nat.succ_pos j)
    rw [Nat.add_sub_cancel, dist_comm] at s
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [ih (by omega), s, dist_triangle (f i) (f j) (f (j+1))]

private theorem axis (he : 0 ≤ E) (f : ℕ → X)
    (step : ∀ t, t ≤ q → 0 < t → dist (f t) (f (t-1)) ≤ l + E)
    {i j : ℕ} (hi : i ≤ q) (hj : j ≤ q) :
    dist (f i) (f j) ≤ |(i:ℝ)*l - j*l| + q*E := by
  have one {u v : ℕ} (uv : u ≤ v) (hv : v ≤ q) :
      dist (f u) (f v) ≤ |(u:ℝ)*l - v*l| + q*E := by
    have bound : (v:ℝ) - u ≤ q := (sub_le_self _ (Nat.cast_nonneg u)).trans (Nat.cast_le.mpr hv)
    linarith only [forward f step uv hv, mul_le_mul_of_nonneg_right bound he,
      neg_le_abs ((u:ℝ)*l-v*l)]
  rcases le_total i j with ij | ji
  · exact one ij hj
  rw [dist_comm, abs_sub_comm]
  exact one ji hi

theorem Layer.upper {f : Map X} (layer : Layer a b c d s l E F q (3*q) f)
    (he : 0 ≤ E) {i j k u v w : ℕ}
    (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) (hu : u ≤ q) (hv : v ≤ q) (hw : w ≤ q) :
    dist (f i j k) (f u v w) ≤ length l i j k u v w + 3*q*E := by
  have xx := axis he (l := l) (fun t => f t j k)
    (fun t ht => (layer t j k ht hj hk (by omega)).px) hi hu
  have yy := axis he (l := l) (fun t => f u t k)
    (fun t ht => (layer u t k hu ht hk (by omega)).py) hj hv
  have zz := axis he (l := l) (f u v)
    (fun t ht => (layer u v t hu hv ht (by omega)).pz) hk hw
  unfold length
  linarith only [xx, yy, zz, dist_triangle4 (f i j k) (f u j k) (f u v k) (f u v w)]

end
end FourBalls.Grid
