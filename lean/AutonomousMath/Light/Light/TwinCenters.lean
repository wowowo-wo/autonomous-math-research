import Light.TwinDense
import Light.TwinRange
import Light.TwinNeighborhood

namespace Light.Twin
open Set UniformSpace
variable {B Y : Type*} [MetricSpace B] [MetricSpace Y]

/-- There is a separated pair of approximate midpoints at arbitrarily
small scales. The first endpoint is within a vanishing fraction of the
scale of the same basepoint z at every precision. -/
def Recurs (L c : ℝ) (z : Y) : Prop :=
  ∀ n : ℕ, ∃ a : Y, ∃ r : ℝ, 0 < r ∧ dist a z < r/((n:ℝ)+1) ∧
    r < 1/((n:ℝ)+1) ∧ ∃ K : ℝ, 0 ≤ K ∧ K ≤ L ∧
      ∃ b u v : Y, Lens K c (1/((n:ℝ)+1)) r a b u v

theorem recurring_lenses [CompleteSpace B] (P : MeshSystem B) (hd : Dense P.vertices)
    {U : Set B} (ho : IsOpen U) {f : U → Y} {C : ℝ} {L : NNReal}
    (hf : LipschitzWith L f) (hc : 0 < C) (h : Controls f C) :
    Dense {z : U | Recurs L (P.τ / (2*C)) (f z)} := by
  refine frequent_centers ho hf.continuous
    (fun n r a => r < 1/((n:ℝ)+1) ∧ ∃ K : ℝ, 0 ≤ K ∧ K ≤ (L:ℝ) ∧
      ∃ b u v : Y, Lens K (P.τ / (2*C)) (1/((n:ℝ)+1)) r a b u v) ?_
  intro V vo vn n
  obtain ⟨o,r,N,i,s,hi,hv,sp,ht,hs⟩ := local_mesh P hd ho vo vn
  have lip : LipschitzWith L (f ∘ i) := by simpa using hf.comp hi.lipschitzWith
  obtain ⟨w,t,tp,tw⟩ := range_lenses N lip hc (restrict_controls hi h) sp hs n
  rw [ht] at tw
  exact ⟨i w,hv w,t,tp,tw⟩

theorem dense_centers (M : ℕ → ℕ) {U : Set (Limit M)} (ho : IsOpen U)
    {f : U → Y} {C : ℝ} {L : NNReal}
    (hf : LipschitzWith L f) (hc : 0 < C) (h : Controls f C) :
    Dense {z : U | Recurs L (1/2 / (2*C)) (f z)} :=
  recurring_lenses ((system M).transported Completion.coe_isometry)
    ((system M).transported_dense Completion.coe_isometry Completion.denseRange_coe (dense M))
    ho hf hc h

end Light.Twin
