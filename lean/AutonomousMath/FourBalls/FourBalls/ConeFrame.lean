import FourBalls.GridLarge
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Finite approximations centered on rescaled grids -/

namespace FourBalls
noncomputable section

open scoped ENNReal

/-- A centered cube of radius `R` with four approximate supporting functions. -/
structure Frame (X : Type*) [PseudoMetricSpace X] (R : ℝ) where
  scale : ℝ
  large : R ≤ scale
  f : ℝ → ℝ → ℝ → X
  a : X
  b : X
  c : X
  d : X
  shift : ℝ
  lower : ∀ p,
    -(1/R) ≤ (sumDist a b c d p - 4*shift) / scale
  labels : ∀ x y z, |x| ≤ R → |y| ≤ R → |z| ≤ R →
    |(dist (f x y z) a - shift) / scale - (x+y+z)| ≤ 4/R ∧
    |(dist (f x y z) b - shift) / scale - (x-y-z)| ≤ 4/R ∧
    |(dist (f x y z) c - shift) / scale - (y-x-z)| ≤ 4/R ∧
    |(dist (f x y z) d - shift) / scale - (z-x-y)| ≤ 4/R
  metric : ∀ x y z u v w, |x| ≤ R → |y| ≤ R → |z| ≤ R →
    |u| ≤ R → |v| ≤ R → |w| ≤ R →
    |dist (f x y z) (f u v w) / scale - (|x-u| + |y-v| + |z-w|)| ≤ 7/R

namespace Frame

variable {X : Type*} [PseudoMetricSpace X] {R l s x u t v a b K : ℝ}

private theorem rounded {q : ℕ} (side : (q : ℝ) = 2*R^2)
    (hR : 0 < R) (hl : 0 ≤ l) (hx : |x| ≤ R) :
    ∃ i : ℕ, i ≤ q ∧ |(i:ℝ)*l - (q*l/2 + R*l*x)| ≤ l := by
  rw [abs_le] at hx
  have lo : 0 ≤ (R+x)*R := mul_nonneg (by linarith) hR.le
  have hi : (R+x)*R ≤ q := by
    rw [side]
    linarith [mul_le_mul_of_nonneg_right hx.2 hR.le]
  refine ⟨_, Nat.floor_le_of_le hi, ?_⟩
  have l₁ := mul_le_mul_of_nonneg_right (Nat.floor_le lo) hl
  have l₂ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((R+x)*R)).le hl
  rw [side, abs_le]
  constructor <;> linarith

private theorem difference (ht : 0 < t)
    (hx : |a - (v + t*x)| ≤ l) (hu : |b - (v + t*u)| ≤ l) :
    |(|a-b| - t*|x-u|)| ≤ 2*l := by
  rw [← abs_of_pos ht, ← abs_mul]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_le] at hx hu ⊢
  constructor <;> linarith

private theorem rescale (hR : 0 < R) (hl : 0 < l)
    (h : |a - R*l*b| ≤ K*l) : |a/(R*l) - b| ≤ K/R := by
  have hp := mul_pos hR hl
  rwa [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,
    ← mul_assoc,div_mul_cancel₀ K hR.ne']

private theorem estimates {a b c d p : X} {i j k y z : ℝ}
    (hR : 0 < R) (hl : 0 < l)
    (hx : |i - (s/2 + R*l*x)| ≤ l)
    (hy : |j - (s/2 + R*l*y)| ≤ l)
    (hz : |k - (s/2 + R*l*z)| ≤ l)
    (data : Grid.Labels a b c d s i j k p K) (hk : K ≤ l) :
    |(dist p a - 3*s/2) / (R*l) - (x+y+z)| ≤ 4/R ∧
    |(dist p b - 3*s/2) / (R*l) - (x-y-z)| ≤ 4/R ∧
    |(dist p c - 3*s/2) / (R*l) - (y-x-z)| ≤ 4/R ∧
    |(dist p d - 3*s/2) / (R*l) - (z-x-y)| ≤ 4/R := by
  obtain ⟨ha,hb,hc,hd⟩ := data
  rw [abs_le] at hx hy hz ha hb hc hd
  refine ⟨?_,?_,?_,?_⟩ <;> apply rescale hR hl <;>
    rw [abs_le] <;> constructor <;> linarith

private theorem distances {i j k i' j' k' y z w : ℝ}
    (hR : 0 < R) (hl : 0 < l)
    (hx : |i - (s/2 + R*l*x)| ≤ l)
    (hy : |j - (s/2 + R*l*y)| ≤ l)
    (hz : |k - (s/2 + R*l*z)| ≤ l)
    (hu : |i' - (s/2 + R*l*u)| ≤ l)
    (hv : |j' - (s/2 + R*l*v)| ≤ l)
    (hw : |k' - (s/2 + R*l*w)| ≤ l)
    (h : |a - (|i-i'| + |j-j'| + |k-k'|)| ≤ l) :
    |a / (R*l) - (|x-u| + |y-v| + |z-w|)| ≤ 7/R := by
  have hp := mul_pos hR hl
  have h₁ := difference hp hx hu
  have h₂ := difference hp hy hv
  have h₃ := difference hp hz hw
  apply rescale hR hl
  rw [abs_le] at h h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h,h₁,h₂,h₃]

/-- For the grid with `2*N^2` steps along each edge, take the
unscaled mesh larger than the error bound. Multiplying this mesh by
`N` gives the divisor, so the rescaled mesh is `1/N`. -/
theorem frame_of_step (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤)
    (N : ℕ) (hn : 0 < N) {h : ℝ} (hh : (D₃ X).toReal < h)
    (stepSize : 200*((2*N^2 : ℕ) : ℝ)^2*h + 1 ≤ l) :
    ∃ g : Frame X N, g.scale = N*l := by
  let q := 2*N^2
  have qpos : 0 < q := by unfold q; positivity
  have side : (q : ℝ) = 2*(N : ℝ)^2 := by simp [q]
  have ph : 0 < h := ENNReal.toReal_nonneg.trans_lt hh
  have ge : 1 ≤ l := (le_add_of_nonneg_left (by positivity)).trans stepSize
  have pl : 0 < l := zero_lt_one.trans_le ge
  have pn : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have pq : (0:ℝ) < q := Nat.cast_pos.mpr qpos
  have step : 16*h ≤ l := by
    have one : (1:ℝ) ≤ q := by exact_mod_cast qpos
    have big := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) one) ph.le
    change 200*(q:ℝ)^2*h + 1 ≤ l at stepSize
    linarith
  have fine : 200*(q:ℝ)^2*h ≤ l := (le_add_of_nonneg_right zero_le_one).trans stepSize
  have fine' : 100*(q:ℝ)^2*h ≤ l := by linarith
  have reach : ∀ r : ℝ, ∃ i : ℕ, i ≤ q ∧
      (|r| ≤ N → |(i:ℝ)*l - (q*l/2 + N*l*r)| ≤ l) := by
    intro r
    by_cases bound : |r| ≤ N
    · obtain ⟨i,hi,err⟩ := rounded side pn pl.le bound
      exact ⟨i,hi,fun _ => err⟩
    exact ⟨0,Nat.zero_le _,fun h' => (bound h').elim⟩
  let J (r : ℝ) := (reach r).choose
  have inside (r : ℝ) : J r ≤ q := (reach r).choose_spec.1
  have close (r : ℝ) (hr : |r| ≤ N) :
      |(J r:ℝ)*l - (q*l/2 + N*l*r)| ≤ l := (reach r).choose_spec.2 hr
  obtain ⟨A,B,C,D,_,lower,grids⟩ := large_grids (s := q*l) (h := h) fin inf
    hh (mul_nonneg pq.le pl.le)
  obtain ⟨f,lab,len⟩ := grids q qpos
  rw [mul_div_cancel_left₀ _ pq.ne'] at lab len
  refine ⟨⟨N*l,le_mul_of_one_le_right pn.le ge,
    fun x y z => f (J x) (J y) (J z), A,B,C,D, 3*(q*l)/2, ?_, ?_, ?_⟩, rfl⟩
  · intro p
    rw [le_div_iff₀ (mul_pos pn pl),neg_mul,← mul_assoc,div_mul_cancel₀ _ pn.ne']
    linarith only [lower p,step]
  · intro x y z hx hy hz
    exact estimates pn pl (close x hx) (close y hy) (close z hz)
      (lab _ _ _ (inside x) (inside y) (inside z)) fine'
  · intro x y z u v w hx hy hz hu hv hw
    exact distances pn pl (close x hx) (close y hy) (close z hz)
      (close u hu) (close v hv) (close w hw)
      ((len _ _ _ _ _ _ (inside x) (inside y) (inside z)
        (inside u) (inside v) (inside w)).trans fine)

theorem exists_frame (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤)
    (N : ℕ) (hn : 0 < N) : Nonempty (Frame X N) := by
  obtain ⟨g,_⟩ := frame_of_step fin inf N hn (lt_add_one _) le_rfl
  exact ⟨g⟩

end Frame
end
end FourBalls
