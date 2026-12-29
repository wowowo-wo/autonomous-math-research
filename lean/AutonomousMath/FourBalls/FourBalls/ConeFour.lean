import FourBalls.ConeSpace
import FourBalls.Threshold

/-! # Exact four-ball intersections in ultralimits -/

namespace FourBalls
noncomputable section
open Filter Topology
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] {D : ConeData X}

namespace Cone

private def error (a b : Cone D) (n : ℕ) := |a.gap b n - dist a b|

private theorem error_limit (a b : Cone D) :
    Tendsto (a.error b) (D.ultra : Filter ℕ) (𝓝 0) := by
  unfold error
  simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp (a.dist_limit b)

private theorem pair {a b : Cone D} {p q t : ℝ} (n : ℕ)
    (ok : dist a b ≤ p + q) (large : a.error b n ≤ t) :
    dist (a.seq n) (b.seq n) ≤ (p+t)*D.scale n + (q+t)*D.scale n := by
  rw [← add_mul,← div_le_iff₀ (D.pos n)]
  change a.gap b n ≤ p+t+(q+t)
  unfold error at large
  rw [abs_le] at large
  linarith

/-- Enlarge all four radii by a common amount that vanishes in the limit. -/
private theorem enlarge {a b c d : Cone D} {p q r s : ℝ}
    (ok : Compatible a b c d p q r s) :
    ∃ e : ℕ → ℝ, Tendsto e (D.ultra : Filter ℕ) (𝓝 0) ∧ ∀ n,
      Compatible (a.seq n) (b.seq n) (c.seq n) (d.seq n)
        ((p+e n)*D.scale n) ((q+e n)*D.scale n) ((r+e n)*D.scale n) ((s+e n)*D.scale n) := by
  let e := fun n => a.error b n + a.error c n + a.error d n +
    b.error c n + b.error d n + c.error d n
  refine ⟨e,?_,?_⟩
  · simpa only [add_zero] using (((((error_limit a b).add (error_limit a c)).add
      (error_limit a d)).add (error_limit b c)).add (error_limit b d)).add (error_limit c d)
  intro n
  have nn (u v : Cone D) : 0 ≤ u.error v n := abs_nonneg _
  have pos : 0 ≤ e n := by
    unfold e error
    positivity
  have radius {r : ℝ} (hr : 0 ≤ r) := mul_nonneg (add_nonneg hr pos) (D.pos n).le
  refine ⟨radius ok.p0,radius ok.q0,radius ok.r0,radius ok.s0,
    pair n ok.ab ?_,pair n ok.ac ?_,pair n ok.ad ?_,pair n ok.bc ?_,
    pair n ok.bd ?_,pair n ok.cd ?_⟩ <;>
    unfold e <;> linarith only [nn a b,nn a c,nn a d,nn b c,nn b d,nn c d]

private theorem shrunk {A B : X} {L u t h : ℝ} (pos : 0 < L)
    (hit : dist A B ≤ (u+t)*L + h) : dist A B / L ≤ u + (t + h/L) := by
  rw [← add_assoc,div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  exact hit

private theorem bounded (a : Cone D) (x : ℕ → X)
    {f : ℕ → ℝ} {p : ℝ} (limit : Tendsto f (D.ultra : Filter ℕ) (𝓝 p))
    (h : ∀ n, dist (x n) (a.seq n) / D.scale n ≤ f n) :
    ∃ C : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ), dist (x n) (D.base n) / D.scale n ≤ C := by
  obtain ⟨K,hk⟩ := a.bound
  refine ⟨p+1+K,?_⟩
  filter_upwards [hk,limit.eventually_le_const (lt_add_one _)] with n hn hi
  refine le_trans ?_ (add_le_add ((h n).trans hi) hn)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (D.pos n).le

/-- A fixed additive error disappears at diverging scales. -/
theorem four {h : ℝ} (hit : Four X h) (D : ConeData X) : Four (Cone D) 0 := by
  intro a b c d p q r s ok
  obtain ⟨e,lim,exp⟩ := enlarge ok
  have pick (n : ℕ) := hit _ _ _ _ _ _ _ _ (exp n)
  let x (n : ℕ) := (pick n).choose
  have err : Tendsto (fun n => e n + h/D.scale n) (D.ultra : Filter ℕ) (𝓝 0) := by
    simpa only [add_zero] using lim.add
      ((tendsto_const_nhds (x := h)).div_atTop (D.grows.mono_left D.free))
  let w : Cone D := ⟨x,bounded a x (err.const_add p)
    (fun n => shrunk (D.pos n) (pick n).choose_spec.xa)⟩
  have radius (u : Cone D) (t : ℝ)
      (get : ∀ n, dist (x n) (u.seq n) ≤ (t+e n)*D.scale n + h) :
      dist w u ≤ t + 0 :=
    le_of_tendsto_of_tendsto' (w.dist_limit u) (err.const_add t)
      fun n => shrunk (D.pos n) (get n)
  exact ⟨w,radius a p (fun n => (pick n).choose_spec.xa),
    radius b q (fun n => (pick n).choose_spec.xb),
    radius c r (fun n => (pick n).choose_spec.xc),
    radius d s (fun n => (pick n).choose_spec.xd)⟩

end Cone

theorem cone_four (fin : D₄ X ≠ ⊤) (D : ConeData X) : Four (Cone D) 0 := by
  obtain ⟨_,_,hit,_⟩ := threshold_near (P := Four X) fin zero_lt_one
  exact Cone.four hit D

end
end FourBalls
