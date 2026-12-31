import Light.MeshRestart
import Light.Midpoints

namespace Light
open Set Metric
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Z]
  [NormedAddCommGroup Y]

/-- Precomposition with an isometric inclusion preserves the same chain control. -/
theorem Controls.isometric_precomp {f : Z → Y} {C : ℝ} (h : Controls f C)
    {i : X → Z} (hi : Isometry i) : Controls (f ∘ i) C := by
  intro r hr E he p q ch
  rw [← hi.dist_eq p q]
  apply h r hr E he (i p) (i q)
  refine ⟨ch.1,?_⟩
  exact ch.2.lift i (fun a b h => ⟨by rw [hi.dist_eq];exact h.1,h.2⟩)

namespace MeshSystem
variable [NormedSpace ℝ Y] [CompleteSpace X] (M : MeshSystem X)

/-- The source of the test map can be any neighborhood of an isometrically
embedded point of the limit. Only the smaller closed ball needs completeness. -/
theorem neighborhood_RNP (hd : Dense M.vertices) (hY : CurveRNP Y)
    {i : X → Z} (hi : Isometry i) (o : X) (U : Set Z) (hu : U ∈ nhds (i o)) :
    ¬ ∃ (f : U → Y) (K : NNReal) (C : ℝ), LipschitzWith K f ∧ 0 < C ∧ Controls f C := by
  obtain ⟨R,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨k,x,y,e,hxy,sm,g⟩ := M.starting_edge hd o (show 0 < R/2 by positivity)
  obtain ⟨N,_⟩ := M.restart e hxy sm g
  let j : closedBall o (R/2) → U := fun z => ⟨i z.val,hs (by
    rw [mem_ball,hi.dist_eq]
    linarith [mem_closedBall.mp z.property])⟩
  have hj : Isometry j := fun _ _ => hi _ _
  let _ : CompleteSpace (closedBall o (R/2)) := isClosed_closedBall.completeSpace_coe
  rintro ⟨f,K,C,hf,hc,light⟩
  exact N.obstruction hY ⟨f ∘ j,K,C,by simpa using hf.comp hj.lipschitzWith,
    hc,light.isometric_precomp hj⟩

/-- Every nonempty open subset of the completed vertex space excludes
Lipschitz light maps into any target with the real-curve RNP. -/
theorem open_obstruction (hd : Dense M.vertices) (hY : CurveRNP Y)
    {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    ¬ ∃ (f : U → Y) (K : NNReal) (C : ℝ), LipschitzWith K f ∧ 0 < C ∧ Controls f C := by
  obtain ⟨o,ho'⟩ := hne
  exact M.neighborhood_RNP hd hY (i := id) (fun _ _ => rfl) o U (ho.mem_nhds ho')

end MeshSystem
end Light
