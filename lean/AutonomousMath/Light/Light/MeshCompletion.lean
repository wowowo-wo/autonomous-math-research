import Light.MeshOpen
import Mathlib.Topology.MetricSpace.Completion

namespace Light
open Set UniformSpace
variable {X Z : Type*} [MetricSpace X] [MetricSpace Z] {i : X → Z}

def imageEdge (i : X → Z) (E : X → X → Prop) (p q : Z) :=
  ∃ x y, E x y ∧ i x = p ∧ i y = q

theorem MeshRoute.transport (hi : Isometry i)
    {E : X → X → Prop} {a b d : ℝ} {x y : X} {S : Set (ℝ × X)}
    (h : MeshRoute E d a b x y S) :
    MeshRoute (imageEdge i E) d a b (i x) (i y)
      ((fun p : ℝ × X => (p.1,i p.2)) '' S) := by
  induction h with
  | edge e len hp hd =>
    rw [image_insert_eq,image_singleton]
    exact .edge ⟨_,_,e,rfl,rfl⟩ len hp (by rw [hi.dist_eq];exact hd)
  | join _ _ ih ik =>
    rw [image_union]
    exact ih.join ik

namespace MeshSystem
variable (M : MeshSystem X)

/-- An isometric image uses exactly the old vertices and routes, now
regarded as points and finite traces in the larger space. -/
noncomputable def transported (hi : Isometry i) : MeshSystem Z where
  E j := imageEdge i (M.E j)
  d := M.d
  source := i M.source
  target := i M.target
  start := by
    obtain ⟨_,h⟩ := M.start
    exact ⟨_,h.transport hi⟩
  replace := by
    rintro j _ _ ⟨x,y,e,rfl,rfl⟩ a b len
    obtain ⟨_,h⟩ := M.replace j x y e a b len
    exact ⟨_,h.transport hi⟩
  τ := M.τ
  pos := M.pos
  good := M.good
  ε := M.ε
  fine := M.fine
  transverse := by
    rintro j hj _ _ ⟨x,y,e,rfl,rfl⟩ a b len
    obtain ⟨S,p,q,ch,hpq,h⟩ := M.transverse j hj x y e a b len
    refine ⟨i '' S,i p,i q,⟨mem_image_of_mem i ch.1,?_⟩,by rw [hi.dist_eq];exact hpq,?_⟩
    · exact ch.2.lift i (fun u v hv =>
        ⟨by rw [hi.dist_eq];exact hv.1,mem_image_of_mem i hv.2⟩)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨T,hT,hm⟩ := h z hz
    exact ⟨_,hT.transport hi,⟨_,hm,rfl⟩⟩

theorem transported_dense (hi : Isometry i) (hr : DenseRange i) (hd : Dense M.vertices) :
    Dense (M.transported hi).vertices := by
  apply (hr.dense_image hi.continuous hd).mono
  rintro _ ⟨z,⟨j,x,y,he,hz⟩,rfl⟩
  exact ⟨j,i x,i y,⟨x,y,he,rfl,rfl⟩,hz.imp (congrArg i) (congrArg i)⟩

/-- All replacement hypotheses may be checked on the precompletion.
The proposed map is defined only on the given open set. -/
theorem completion_open_obstruction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hd : Dense M.vertices) (hY : CurveRNP Y)
    {U : Set (Completion X)} (ho : IsOpen U) (hne : U.Nonempty) :
    ¬ ∃ (f : U → Y) (K : NNReal) (C : ℝ), LipschitzWith K f ∧ 0 < C ∧ Controls f C :=
  (M.transported Completion.coe_isometry).open_obstruction
    (M.transported_dense Completion.coe_isometry Completion.denseRange_coe hd) hY ho hne

end MeshSystem
end Light
