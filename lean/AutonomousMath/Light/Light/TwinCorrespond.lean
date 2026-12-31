import Light.TwinSpace

namespace Light.Twin
open Set Metric Filter
variable {Y Z I : Type*} [MetricSpace Y] [MetricSpace Z]
  {z : Y} {o : Z} {r R e : ℝ}

/-- Extend an approximate correspondence of two finite nets to the
larger source ball while fixing the center exactly. -/
theorem net_approximation (rp : 0 < r) (ep : 0 < e) (p : I → Y) (q : I → Z)
    (a : I) (pa : p a = z) (qa : q a = o)
    (inside : ∀ j, p j ∈ closedBall z ((R+e)*r))
    (src : ∀ x ∈ closedBall z ((R+e)*r), ∃ j, dist x (p j) < e/8*r)
    (dst : ∀ v ∈ closedBall o R, ∃ j, dist (q j) v < 2*(e/8))
    (d : ∀ j k, |dist (q j) (q k) - dist (p j) (p k)/r| < e/8) :
    Approx z o r R e := by
  classical
  let S := closedBall z ((R+e)*r)
  have pick (x : Y) : ∃ j, (x = z → j = a) ∧ (x ∈ S → dist x (p j) < e/8*r) := by
    by_cases hx : x = z
    · exact ⟨a,fun _ => rfl,fun _ => by rw [hx,pa,dist_self];positivity⟩
    by_cases mem : x ∈ S
    · obtain ⟨j,hj⟩ := src x mem
      exact ⟨j,fun h => (hx h).elim,fun _ => hj⟩
    exact ⟨a,fun _ => rfl,fun h => (mem h).elim⟩
  choose i hi near using pick
  refine ⟨q ∘ i,by simp [hi z rfl,qa],?_,?_⟩
  · intro x hx y hy
    have close := dist_dist_dist_le x y (p (i x)) (p (i y))
    rw [Real.dist_eq] at close
    have diff : |dist x y/r - dist (p (i x)) (p (i y))/r| < e/4 := by
      rw [← sub_div,abs_div,abs_of_pos rp,div_lt_iff₀ rp]
      linarith only [close,near x hx,near y hy]
    simp only [Function.comp_apply]
    obtain ⟨d₁,d₂⟩ := abs_lt.mp (d (i x) (i y))
    obtain ⟨u,v⟩ := abs_lt.mp diff
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  intro v hv
  obtain ⟨j,hj⟩ := dst v hv
  refine ⟨p j,inside j,?_⟩
  have l : dist (p (i (p j))) (p j)/r < e/8 :=
    (div_lt_iff₀ rp).mpr (by rw [dist_comm];exact near _ (inside j))
  simp only [Function.comp_apply]
  linarith only [ep,hj,l,(abs_lt.mp (d (i (p j)) j)).2,dist_triangle (q (i (p j))) (q j) v]

end Light.Twin
