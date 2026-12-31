import Light.TwinProper
import Light.TwinCorrespond
import Light.TwinRealization

namespace Light.Twin
open Set Metric Filter
universe u
variable {Y Z : Type u} [MetricSpace Y] [MetricSpace Z] {z : Y} {o : Z}
  {r : ℕ → ℝ} {l : Ultrafilter ℕ}

/-- Uniform covering numbers provide finite labels whose mutual
distances calibrate approximations of both balls. -/
theorem real_approx (h : Covers Y) (hr : ∀ i, 0 < r i) (m : Realization z r l Z o)
    {R e : ℝ} (rp : 0 < R) (ep : 0 < e) :
    ∀ᶠ i in (l : Filter ℕ), Approx z o (r i) R e := by
  have sp := add_pos rp ep
  have kp : 0 < e/8 := by positivity
  obtain ⟨N,net⟩ := h _ _ sp kp
  choose p hp cover using fun i => net z _ (hr i)
  have full := net_dense hr m (lt_add_of_pos_right R ep) kp p hp cover
  let a : Option (Fin N) → ℕ → Y
    | none => fun _ => z
    | some j => fun i => p i j
  have bound (j) (i) : dist (a j i) z ≤ (R+e)*r i := by
    cases j with
    | none => exact (dist_self _).trans_le (mul_pos sp (hr i)).le
    | some k => exact hp i k
  have good : ∀ᶠ i in (l : Filter ℕ), ∀ j k,
      |dist (m.pt (a j)) (m.pt (a k)) - dist (a j i) (a k i)/r i| < e/8 := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    have g := m.limit (a j) (a k) ⟨_,bound j⟩ ⟨_,bound k⟩
    filter_upwards [Metric.tendsto_nhds.mp g _ kp] with i hi
    rw [abs_sub_comm,← Real.dist_eq]
    exact hi
  filter_upwards [good] with i hi
  refine net_approximation (hr i) ep (fun j => a j i) (fun j => m.pt (a j))
    none rfl m.origin (fun j => mem_closedBall.mpr (bound j i)) ?_ ?_ hi
  · intro y hy
    obtain ⟨j,hj⟩ := cover i y hy
    exact ⟨some j,hj⟩
  intro v hv
  obtain ⟨j,hj⟩ := full v hv
  exact ⟨some j,hj⟩

end Light.Twin
