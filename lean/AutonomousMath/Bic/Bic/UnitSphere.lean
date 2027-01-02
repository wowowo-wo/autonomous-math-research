import Bic.Proper
import Bic.Axis
import Bic.Separation
import Bic.Hull

/-! # Rigidity on the axis and the geometry of the sphere in the hull -/
noncomputable section
open Set
namespace Bic.Sector
variable {X : Type*} [MetricSpace X] {i : Sector → X} {σ : X → X → ℝ → X}

theorem axis_ray (hi : Model i) (hr : Radial i true σ) :
    ∃ z, BasedRay σ (i o) z := by
  let z := fun r : ℝ => i (axis (max r 0) (le_max_right _ _))
  have he (r : ℝ) (h : 0 ≤ r) : z r = i (axis r h) := by
    simp [z,axis,max_eq_left h]
  refine ⟨z,he 0 le_rfl,?_,?_⟩
  · intro a ha b hb
    rw [he a ha,he b hb,hi,gauge,cost_dominated]
    · rfl
    · simp [axis]
  · intro a ha t ht
    rw [he a ha,hr _ t ht,he (t*a) (mul_nonneg ht.1 ha)]
    simp [shrink,ht,axis]

theorem only_one (h : Hyper X) (hi : Model i) (ht : Tight i)
    (hσ : ExtendsBicombing ∅ σ) (hr : Radial i true σ)
    (z w : ℝ → X) (hz : BasedRay σ (i o) z) (hw : BasedRay σ (i o) w)
    (r : ℝ) (hp : 0 ≤ r) : z r = w r :=
  (only_axis h hi ht hσ hr hz r hp).trans (only_axis h hi ht hσ hr hw r hp).symm

theorem sphere_hyper (hi : Model i) (h : Hyper X) (ht : Tight i) :
    Hyper {z : X // dist z (i o) = 1} := by
  intro B hb
  let C := (fun p : {z : X // dist z (i o) = 1} × ℝ => (p.1.val,p.2)) '' B
  have hc : ∀ c ∈ C, dist c.1 (i o) = 1 ∧ dist c.1 (i far) = 3 ∧ 0 ≤ c.2 := by
    rintro _ ⟨p,hp,rfl⟩
    have hv : 4 * dist p.1.val (i o) ≤ far.r := by rw [p.1.property]; norm_num [far,axis]
    have hf := dist_far hi h ht hv
    have aa := hb p hp p hp
    rw [dist_self] at aa
    dsimp only
    rw [p.1.property] at hf
    norm_num [far,axis] at hf
    exact ⟨p.1.property,hf,by linarith⟩
  have hof : dist (i o) (i far) = 4 := by rw [dist_comm,hi,gauge_o]; rfl
  let D : Set (X × ℝ) := insert (i o,1) (insert (i far,3) C)
  have hd : PairwiseBalls D := by
    intro a ha b hbb
    simp only [D,mem_insert_iff] at ha hbb
    rcases ha with rfl|rfl|ha <;> rcases hbb with rfl|rfl|hbb
    · simp
    · dsimp; linarith
    · rw [dist_comm]; dsimp; linarith [hc b hbb]
    · rw [dist_comm]; dsimp; linarith
    · simp
    · rw [dist_comm]; dsimp; linarith [hc b hbb]
    · dsimp; linarith [hc a ha]
    · dsimp; linarith [hc a ha]
    · obtain ⟨p,hp,rfl⟩ := ha
      obtain ⟨q,hq,rfl⟩ := hbb
      exact hb p hp q hq
  obtain ⟨z,hz⟩ := h D hd
  have a : dist z (i o) ≤ 1 := hz (i o,1) (Or.inl rfl)
  have b : dist z (i far) ≤ 3 := hz (i far,3) (Or.inr (Or.inl rfl))
  have he : dist z (i o) = 1 := by linarith [dist_triangle_left (i o) (i far) z]
  exact ⟨⟨z,he⟩,fun p hp => hz (p.1.val,p.2) (Or.inr (Or.inr ⟨p,hp,rfl⟩))⟩
end Bic.Sector
