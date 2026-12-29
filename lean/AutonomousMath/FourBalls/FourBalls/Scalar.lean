import FourBalls.Transfer

/-! # The compatible total, the scalar error bound and a four-point radius bound -/

namespace FourBalls

variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X}
  {p q r s h e L D : ℝ}

private theorem via (x a b : X) : dist a b ≤ dist x a + dist x b := by
  rw [dist_comm x a]
  exact dist_triangle _ _ _

theorem Compatible.pairing_le (v : Compatible a b c d p q r s) :
    pairing a b c d ≤ p + q + r + s := by
  exact max_le (by linarith only [v.ab, v.cd]) (max_le
    (by linarith only [v.ac, v.bd]) (by linarith only [v.ad, v.bc]))

/-- Each pair sum is the midpoint between its distance and the total
minus the opposite distance. The total can equal the largest pairing. -/
theorem least_total (a b c d : X) :
    ∃ p q r s, Compatible a b c d p q r s ∧ p + q + r + s = pairing a b c d := by
  let M := pairing a b c d
  have ab : dist a b + dist c d ≤ M := le_max_left _ _
  have ac : dist a c + dist b d ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have ad : dist a d + dist b c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let p := (M + dist a b + dist a c + dist a d - dist b c - dist b d - dist c d) / 4
  let q := (M + dist a b + dist b c + dist b d - dist a c - dist a d - dist c d) / 4
  let r := (M + dist a c + dist b c + dist c d - dist a b - dist a d - dist b d) / 4
  let s := (M + dist a d + dist b d + dist c d - dist a b - dist a c - dist b c) / 4
  refine ⟨p, q, r, s, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold p
      linarith only [ab, via a b c, via a b d]
    · unfold q
      linarith only [ab, dist_triangle a b c, dist_triangle a b d]
    · unfold r
      linarith only [ab, dist_triangle a c d, dist_triangle b c d]
    · unfold s
      linarith only [ab, dist_triangle_right a c d, dist_triangle_right b c d]
    all_goals dsimp [p, q, r, s]; linarith only [ab, ac, ad]
  · change p + q + r + s = M
    unfold p q r s
    ring

/-- A lower bound for the sum of distances gives a necessary common error. -/
theorem scalar_lower (lower : ∀ y, L ≤ sumDist a b c d y)
    (he : 0 ≤ e) (hit : Meets a b c d p q r s x e) :
    max 0 ((L - (p + q + r + s)) / 4) ≤ e := by
  have lx := lower x
  unfold sumDist at lx
  exact max_le he (by linarith only [lx, hit.xa, hit.xb, hit.xc, hit.xd])

/-- Add all unused slack to the first distance. This gives a compatible
vector of the required total with the original point as an exact witness. -/
theorem scalar_upper (tri : Triple X h) (hh : 0 ≤ h)
    (v : Compatible a b c d p q r s) (he : 0 ≤ e)
    (near : sumDist a b c d x ≤ p + q + r + s + 4 * e) :
    ∃ y, Meets a b c d p q r s y (e + 3 * h) := by
  let u := p + q + r + s + 4 * e - (dist x b + dist x c + dist x d)
  have hx : dist x a ≤ u := by
    unfold sumDist at near
    unfold u
    linarith only [near]
  have source : Compatible a b c d u (dist x b) (dist x c) (dist x d) :=
    ⟨dist_nonneg.trans hx, dist_nonneg, dist_nonneg, dist_nonneg,
      (via x a b).trans (add_le_add_left hx _), (via x a c).trans (add_le_add_left hx _),
      (via x a d).trans (add_le_add_left hx _), via x b c, via x b d, via x c d⟩
  have target : Compatible a b c d (p+e) (q+e) (r+e) (s+e) :=
    ⟨add_nonneg v.p0 he, add_nonneg v.q0 he, add_nonneg v.r0 he, add_nonneg v.s0 he,
      by linarith [v.ab], by linarith [v.ac], by linarith [v.ad],
      by linarith [v.bc], by linarith [v.bd], by linarith [v.cd]⟩
  have exact_hit : Meets a b c d u (dist x b) (dist x c) (dist x d) x 0 :=
    ⟨by simpa, by simp, by simp, by simp⟩
  obtain ⟨y, hit⟩ := transfer tri hh le_rfl source target
    (by unfold u; ring) exact_hit
  exact ⟨y, by linarith only [hit.xa], by linarith only [hit.xb],
    by linarith only [hit.xc], by linarith only [hit.xd]⟩

/-- Meet the tripod radii of the first three points, then estimate the
fourth distance along the two paths through the first pair. -/
theorem tripod_sum (tri : Triple X h)
    (v : Compatible a b c d (D/2) (D/2) (D/2) (D/2)) :
    ∃ x, sumDist a b c d x ≤ 2 * D + dist a b + 4 * h := by
  obtain ⟨x, xa, xb, xc⟩ := tri a b c
    ((dist a b + dist a c - dist b c) / 2)
    ((dist a b + dist b c - dist a c) / 2)
    ((dist a c + dist b c - dist a b) / 2)
    (by linarith only [via a b c]) (by linarith only [dist_triangle a b c])
    (by linarith only [dist_triangle_right a b c])
    (by linarith) (by linarith) (by linarith)
  refine ⟨x, ?_⟩
  unfold sumDist
  linarith only [xa, xb, xc, dist_triangle x a d, dist_triangle x b d, v.ad, v.bd, v.ac, v.bc]

theorem diameter_pair (tri : Triple X h) (hh : 0 ≤ h)
    (v : Compatible a b c d (D/2) (D/2) (D/2) (D/2)) :
    ∃ x, Meets a b c d 0 0 0 0 x (D/2 + dist a b/4 + 4 * h) := by
  obtain ⟨x, hx⟩ := tripod_sum tri v
  have he : 0 ≤ dist a b / 4 + h := add_nonneg (div_nonneg dist_nonneg (by norm_num)) hh
  obtain ⟨y, hit⟩ := scalar_upper tri hh v he (x := x) (by linarith only [hx])
  exact ⟨y, by linarith only [hit.xa], by linarith only [hit.xb],
    by linarith only [hit.xc], by linarith only [hit.xd]⟩

theorem diameter_upper (tri : Triple X h) (hh : 0 ≤ h)
    (v : Compatible a b c d (D/2) (D/2) (D/2) (D/2)) :
    ∃ x, Meets a b c d 0 0 0 0 x (3 * D / 4 + 4 * h) := by
  obtain ⟨x, hit⟩ := diameter_pair tri hh v
  have le : D/2 + dist a b/4 + 4 * h ≤ 3 * D / 4 + 4 * h := by linarith only [v.ab]
  exact ⟨x, hit.xa.trans (add_le_add_right le _), hit.xb.trans (add_le_add_right le _),
    hit.xc.trans (add_le_add_right le _), hit.xd.trans (add_le_add_right le _)⟩

theorem equal_upper (tri : Triple X h) (hh : 0 ≤ h) (v : Compatible a b c d p p p p) :
    ∃ x, Meets a b c d p p p p x (p / 2 + 4 * h) := by
  have vv : Compatible a b c d (2*p/2) (2*p/2) (2*p/2) (2*p/2) := by
    rwa [show 2*p/2 = p by ring]
  obtain ⟨x, hit⟩ := diameter_upper tri hh vv
  exact ⟨x, by linarith only [hit.xa], by linarith only [hit.xb],
    by linarith only [hit.xc], by linarith only [hit.xd]⟩

end FourBalls
