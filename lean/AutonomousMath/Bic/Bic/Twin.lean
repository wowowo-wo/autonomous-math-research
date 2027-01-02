import Bic.TwinComparison
import Bic.RankGap

/-! # Straight unit-speed paths attaining the two-thirds power

The length is `N^3` and the midpoint distance is `N^2 / 4`. The same parameters
give a uniform bound on the one-sided error of the map to the sup plane.
-/
noncomputable section
open Set
namespace Bic.Rank.Twin

variable {N s t a b : ℝ}

private lemma abs_convex (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (s t z : ℝ) :
    |a*s + b*t - z| ≤ a*|s-z| + b*|t-z| := by
  rw [show a*s + b*t - z = a*(s-z) + b*(t-z) by
    rw [show a = 1-b by linarith only [hab]]; ring]
  simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
    abs_add_le (a*(s-z)) (b*(t-z))

private lemma max_convex (ha : 0 ≤ a) (hb : 0 ≤ b) {p q r x y z : ℝ}
    (h₁ : p ≤ a*q + b*r) (h₂ : x ≤ a*y + b*z) :
    max p x ≤ a * max q y + b * max r z := by
  rw [mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ hb]
  exact max_le (h₁.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (h₂.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

private lemma d_convex (hN : 4 ≤ N) (i j : Bool) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (s t z : ℝ) :
    d N i j (a*s + b*t) z ≤ a*d N i j s z + b*d N i j t z := by
  have h := abs_convex ha hb hab s t z
  cases i <;> cases j <;> simp only [d, cross]
  · exact h
  · refine max_convex ha hb h ?_
    apply sub_nonneg.mp
    rw [show a*quad N s z + b*quad N t z - quad N (a*s+b*t) z =
        a*b*(s-t)^2 / N^4 by
      rw [show a = 1-b by linarith only [hab]]
      unfold quad
      ring]
    exact div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (pow_pos (pos hN) _).le
  · rw [abs_sub_comm z (a*s+b*t), abs_sub_comm z s, abs_sub_comm z t]
    refine max_convex ha hb h (le_of_eq ?_)
    rw [show a = 1-b by linarith only [hab]]
    unfold quad height
    ring
  · exact h

/-- The unit-speed parametrization, extended constantly past either endpoint. -/
def arm (hN : 4 ≤ N) (i : Bool) (s : ℝ) : Space hN :=
  let u := projIcc 0 (N^3) (pow_pos (pos hN) _).le s
  ⟨i, u, u.property⟩

lemma arm_eq (hN : 4 ≤ N) (i : Bool) (hs : s ∈ Icc 0 (N^3)) :
    arm hN i s = ⟨i, s, hs⟩ := by
  simp [arm, projIcc_of_mem _ hs]

lemma arm_dist (hN : 4 ≤ N) (i : Bool) (hs : s ∈ Icc 0 (N^3)) (ht : t ∈ Icc 0 (N^3)) :
    dist (arm hN i s) (arm hN i t) = |s - t| := by
  rw [arm_eq hN i hs, arm_eq hN i ht, dist_def]
  exact d_self i s t

/-- Distances to every point of the space are convex along either arm. -/
theorem straight (hN : 4 ≤ N) (i : Bool) (hs : s ∈ Icc 0 (N^3)) (ht : t ∈ Icc 0 (N^3))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (z : Space hN) :
    dist (arm hN i (a*s + b*t)) z ≤ a*dist (arm hN i s) z + b*dist (arm hN i t) z := by
  have hu : a*s + b*t ∈ Icc 0 (N^3) := by
    refine ⟨add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hb ht.1), ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hs.2 ha)
      (mul_le_mul_of_nonneg_left ht.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  rw [arm_eq hN i hs, arm_eq hN i ht, arm_eq hN i hu]
  exact d_convex hN i z.side ha hb hab s t z.time

theorem testPath (hN : 4 ≤ N) (i : Bool) : TestPath (arm hN i) (N^3) := by
  refine ⟨fun _ hs _ ht => (arm_dist hN i hs ht).le, ?_⟩
  intro u r hl hr hp z
  have hs : u-r ∈ Icc 0 (N^3) := ⟨hl, by linarith⟩
  have ht : u+r ∈ Icc 0 (N^3) := ⟨by linarith, hr⟩
  have h := straight hN i hs ht (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num) z
  rw [show 1/2*(u-r) + 1/2*(u+r) = u by ring] at h
  linarith only [h]

/-- The space is the union of two compact geodesic segments. -/
theorem compact (hN : 4 ≤ N) : IsCompact (univ : Set (Space hN)) := by
  have h (i : Bool) : IsCompact (arm hN i '' Icc 0 (N^3)) :=
    isCompact_Icc.image_of_continuousOn (testPath hN i).cont
  have hcover : (univ : Set (Space hN)) =
      arm hN false '' Icc 0 (N^3) ∪ arm hN true '' Icc 0 (N^3) := by
    symm
    apply eq_univ_of_forall
    rintro ⟨_|_, t, ht⟩
    · exact Or.inl ⟨t, ht, arm_eq hN false ht⟩
    · exact Or.inr ⟨t, ht, arm_eq hN true ht⟩
  rw [hcover]
  exact (h false).union (h true)

theorem separation (hN : 4 ≤ N) (ht : t ∈ Icc 0 (N^3)) :
    dist (arm hN false t) (arm hN true t) = height N t := by
  rw [arm_eq hN false ht, arm_eq hN true ht]
  change max |t-t| (quad N t t) = _
  simp [quad, max_eq_right (height_nonneg hN ht)]

theorem at_zero (hN : 4 ≤ N) : dist (arm hN false 0) (arm hN true 0) = 0 := by
  rw [separation hN ⟨le_rfl, (pow_pos (pos hN) 3).le⟩]
  simp [height]

theorem at_end (hN : 4 ≤ N) : dist (arm hN false (N^3)) (arm hN true (N^3)) = 0 := by
  rw [separation hN ⟨(pow_pos (pos hN) 3).le, le_rfl⟩]
  simp [height]

theorem at_mid (hN : 4 ≤ N) :
    dist (arm hN false (N^3 / 2)) (arm hN true (N^3 / 2)) = N^2 / 4 := by
  have h₃ := pow_pos (pos hN) 3
  rw [separation hN ⟨by linarith, by linarith⟩, height, div_eq_iff (pow_pos (pos hN) 4).ne']
  ring

/-- The finite-length lower-bound example with both parameters explicit. -/
theorem sharp (hN : 4 ≤ N) :
    TestPath (arm hN false) (N^3) ∧ TestPath (arm hN true) (N^3) ∧
    dist (arm hN false 0) (arm hN true 0) = 0 ∧
    dist (arm hN false (N^3)) (arm hN true (N^3)) = 0 ∧
    dist (arm hN false (N^3 / 2)) (arm hN true (N^3 / 2)) = N^2 / 4 ∧
    ∀ p q : Space hN, max |x p - x q| |y p - y q| ≤ dist p q ∧
      dist p q ≤ max |x p - x q| |y p - y q| + 1/4 :=
  ⟨testPath hN false, testPath hN true, at_zero hN, at_end hN, at_mid hN, compare⟩

end Bic.Rank.Twin
