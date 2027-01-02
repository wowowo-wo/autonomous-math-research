import Bic.UnitSphere
import Bic.CubeSelect

/-! # A proper hyperconvex space with a single based ray or a compact cube of rays -/
noncomputable section
open Set Filter
namespace Bic
namespace Sector
variable {X : Type*} [MetricSpace X] {i : Sector → X}

theorem sphere_cube (hi : Model i) (h : Hyper X) :
    ∃ f : Box width → X, (∀ a, dist (f a) (i o) = 1) ∧
      ∀ a b, dist (f a) (f b) = BoxGap a b := by
  have hm (j : ℕ) (x : X) (hx : x ∈ ({i (posEnd j),i (negEnd j)} : Set X)) :
      ∃ p ∈ ({posEnd j,negEnd j} : Set Sector), i p = x := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨_,Or.inl rfl,rfl⟩
    · exact ⟨_,Or.inr rfl,rfl⟩
  apply cube_of_pairs h (fun j => i (posEnd j)) (fun j => i (negEnd j)) _ (i far) width ρ
  · intro j
    obtain ⟨hp,hu⟩ := width_bound j
    exact ⟨hp,by linarith⟩
  · intro j
    rw [hi,opposite]
  · intro j k hn x hx y hy
    obtain ⟨p,hp,rfl⟩ := hm j x hx
    obtain ⟨q,hq,rfl⟩ := hm k y hy
    rw [hi]
    exact cross j k hn p hp q hq
  · rw [dist_comm,hi,gauge_o]; rfl
  · intro j x hx
    obtain ⟨p,hp,rfl⟩ := hm j x hx
    rw [hi]
    exact (pole_bounds j p hp).1
  · intro j x hx
    obtain ⟨p,hp,rfl⟩ := hm j x hx
    rw [hi]
    exact (pole_bounds j p hp).2

end Sector

/-- The two choices are made on one and the same proper metric space.
The single-ray assertion refers to agreement at every nonnegative time.
For the other choice, the time-one images exhaust a hyperconvex sphere
containing the indicated sup cube with positive widths tending to zero. -/
theorem proper_boundary_switch :
    ∃ X : Type, ∃ _ : MetricSpace X, ProperSpace X ∧ Hyper X ∧
    ∃ (o : X) (σ τ : X → X → ℝ → X), ExtendsBicombing ∅ σ ∧ ExtendsBicombing ∅ τ ∧
      (∃ z, BasedRay σ o z) ∧
      (∀ z w, BasedRay σ o z → BasedRay σ o w → ∀ r : ℝ, 0 ≤ r → z r = w r) ∧
      (∀ x, dist x o = 1 → ∃ z, BasedRay τ o z ∧ z 1 = x) ∧
      (∀ z w, BasedRay τ o z → BasedRay τ o w → ∀ t : ℝ, 0 ≤ t →
        dist (z t) (w t) = t * dist (z 1) (w 1)) ∧
      Hyper {z : X // dist z o = 1} ∧
      ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (nhds 0) ∧
        ∃ f : Box δ → X, (∀ a, dist (f a) o = 1) ∧
          ∀ a b, dist (f a) (f b) = BoxGap a b := by
  have : Nonempty Sector := ⟨Sector.o⟩
  obtain ⟨X,m,h,i,hi,ht⟩ :=
    pseudoHull Sector Sector.gauge Sector.gauge_self Sector.gauge_comm Sector.gauge_tri
  have hr : Sector.Model i := hi
  obtain ⟨σ,hσ,hs⟩ := hr.select ht h true
  obtain ⟨τ,hτ,hf⟩ := hr.select ht h false
  have hc := Sector.cone h hr ht hτ hf
  exact ⟨X,m,Sector.proper hi h ht,h,i Sector.o,σ,τ,hσ,hτ,
    Sector.axis_ray hr hs,Sector.only_one h hr ht hσ hs,hc.realizes,
    fun _ _ hz hw => hc.ray_scale hz hw, Sector.sphere_hyper hr h ht,
    Sector.width,fun j => (Sector.width_bound j).1,Sector.width_zero,Sector.sphere_cube hr h⟩
end Bic
