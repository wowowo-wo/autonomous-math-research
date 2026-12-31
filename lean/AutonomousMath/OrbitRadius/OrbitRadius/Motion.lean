import OrbitRadius.Nearest
import OrbitRadius.Segment

namespace OrbitRadius.Bounds

variable {B Q : Type} {r : Mat B} {d : Mat Q} (c : Bounds r d) {R : ℝ}

noncomputable def motion (ha : c.A ≤ 2*R) (f : Mat (B × Q))
    (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) : Mat (B × Q) :=
  segment f (c.center f ha) t l u

theorem slice (ha : c.A ≤ 2*R) (f g : Mat (B × Q)) (t : ℝ) (l : 0 ≤ t)
    (u : t ≤ 1) (a b : B × Q) :
    |(c.motion ha f t l u).d a b - (c.motion ha g t l u).d a b| ≤ |f.d a b - g.d a b| := by
  have h := c.nonexp ha f g a b
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have k := sub_nonneg.mpr u
  simp only [motion,segment]
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ l,
      mul_le_mul_of_nonneg_left (neg_le_abs (f.d a b - g.d a b)) k]
  linarith only [mul_le_mul_of_nonneg_left h₂ l,
    mul_le_mul_of_nonneg_left (le_abs_self (f.d a b - g.d a b)) k]

theorem speed (ha : c.A ≤ 2*R) (hm : c.M ≤ R) {f : Mat (B × Q)} (hf : Realizes r d f)
    (t s : ℝ) (lt : 0 ≤ t) (ut : t ≤ 1) (ls : 0 ≤ s) (us : s ≤ 1) (a b : B × Q) :
    |(c.motion ha f t lt ut).d a b - (c.motion ha f s ls us).d a b| ≤ |t-s| * R := by
  obtain ⟨h,k⟩ := c.center_error f ha hm f hf a b
  have w : |(c.center f ha).d a b - f.d a b| ≤ R := abs_le.mpr ⟨by linarith,by linarith⟩
  have e : (c.motion ha f t lt ut).d a b - (c.motion ha f s ls us).d a b =
      (t-s)*((c.center f ha).d a b - f.d a b) := by
    simp only [motion,segment]
    linarith
  rw [e,abs_mul]
  exact mul_le_mul_of_nonneg_left w (abs_nonneg _)

end OrbitRadius.Bounds
