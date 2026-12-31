import Light.TwinTarget
import Light.TwinObstruction
namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

open UniformSpace Metric Filter Charts
variable {Y H : Type*} [MetricSpace Y] [NormedAddCommGroup H]

theorem open_flat (M : ℕ → ℕ) {U : Set (Limit M)} (ho : IsOpen U) (hne : U.Nonempty)
    (cn : CN H) (flat : ∀ (x : ℕ → Y) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      Tendsto r atTop (nhds 0) → PointedLimit H x r) :
    ¬ ∃ (f : U → Y) (L : NNReal) (C : ℝ), LipschitzWith L f ∧ 0 < C ∧ Controls f C := by
  let P := (system M).transported Completion.coe_isometry
  have hd : Dense P.vertices := (system M).transported_dense Completion.coe_isometry
    Completion.denseRange_coe (dense M)
  obtain ⟨o,hu⟩ := hne
  obtain ⟨R,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hu)
  obtain ⟨k,x,y,e,hxy,sm,g⟩ := P.starting_edge hd o (show 0 < R/2 by positivity)
  obtain ⟨N,_⟩ := P.restart e hxy sm g
  let i : closedBall o (R/2) → U := fun z => ⟨z.val,hs (by
    rw [mem_ball]
    linarith [mem_closedBall.mp z.property])⟩
  have hi : Isometry i := fun _ _ => rfl
  rintro ⟨f,L,C,hf,hc,h⟩
  refine flat_obstruction N cn flat ⟨f ∘ i,L,C,by simpa using hf.comp hi.lipschitzWith,hc,?_⟩
  intro r hp D hD a b ch
  rw [← hi.dist_eq]
  exact h r hp D hD _ _ ⟨ch.1,ch.2.lift i (fun s t w =>
    ⟨by rw [hi.dist_eq];exact w.1,w.2⟩)⟩

theorem open_surface (M : ℕ → ℕ) {U : Set (Limit M)} (ho : IsOpen U) (hne : U.Nonempty)
    {B : Type*} [MetricSpace B] [CompactSpace Y] {g : Y ≃ₜ B} {o : Y}
    (S : Stages B Plane (g o)) (hs : Asymptotic g o)
    (hreg : ∀ p : Y, p ≠ o → Regular Plane p) :
    ¬ ∃ (f : U → Y) (L : NNReal) (C : ℝ), LipschitzWith L f ∧ 0 < C ∧ Controls f C :=
  open_flat M ho hne (hilbert_cn (H:=Plane))
    fun x _ hr hz => moving_euclidean_plane S hs hreg x hr hz

end
end Light.Twin
