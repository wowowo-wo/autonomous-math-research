import Bic.SectorJoint
import Bic.Dilation

/-! # Simultaneous prescription and the full sphere of linear directions -/
noncomputable section
namespace Bic.Sector
variable {X : Type*} [MetricSpace X] {i : Sector → X}

def Radial (i : Sector → X) (e : Bool) (σ : X → X → ℝ → X) : Prop :=
  ∀ x : Sector, ∀ t ∈ I, σ (i o) (i x) t = i (shrink e x t)

theorem Model.select (hi : Model i) (ht : Tight i) (h : Hyper X) (e : Bool) :
    ∃ σ, ExtendsBicombing ∅ σ ∧ Radial i e σ := by
  let D : Set (ℝ → X) := {p | (∃ z : X, p = fun _ => z) ∨ (∃ x, p = i ∘ shrink e x)}
  have hh (x y : Sector) : Joint (i ∘ shrink e x) (fun _ => i y) := by
    intro a ha b hb u _ v _ t hl
    simpa only [mix_same,Function.comp_apply,shrink_one] using
      hi.joint e x y a ha b hb _ oneI _ oneI t hl
  have hd : Compatible D := by
    refine ⟨fun z => Or.inl ⟨z,rfl⟩,?_⟩
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩) _ (⟨y,rfl⟩ | ⟨y,rfl⟩)
    · intro _ _ _ _ _ _ _ _ t _
      exact (mix_same _ t).symm.le
    · intro a ha b hb u hu v hv t hl
      rw [dist_comm x,dist_comm x,dist_comm x]
      exact ht.constant h (hh y) x _ hu _ hv _ ha _ hb _ hl
    · exact ht.constant h (hh x) y
    · exact hi.joint e x y
  obtain ⟨σ,hσ⟩ := extension h hd
  refine ⟨σ,{hσ with prescribed := fun p hp => False.elim hp},?_⟩
  intro x t hl
  simpa only [Function.comp_apply,hi.start,shrink_one] using
    hσ.prescribed (i ∘ shrink e x) (Or.inr ⟨x,rfl⟩) t hl


theorem horizontal {t : ℝ} (ht : t ∈ I) (x y : Sector) :
    gauge (shrink false x t) (shrink false y t) = t * gauge x y := by
  simpa [gauge,shrink,ht,mul_sub] using scale (x.r-y.r) (x.x-y.x) ht.1

theorem horizontal_onto {t : ℝ} (ht : t ∈ I) (hp : 0 < t) (x : Sector) :
    ∃ y : Sector, x = shrink false y t := by
  have hf : 100*(x.x/t) ≤ x.r/t := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right x.thin hp.le
  refine ⟨⟨x.r/t,x.x/t,div_nonneg x.pos hp.le,hf⟩,?_⟩
  simp [shrink,ht,mul_div_cancel₀ _ hp.ne']

theorem cone (h : Hyper X) (hi : Model i) (ht : Tight i)
    {σ : X → X → ℝ → X} (hσ : ExtendsBicombing ∅ σ) (hr : Radial i false σ) : Cone σ (i o) := by
  have hc (t : ℝ) (hl : t ∈ I) (hp : 0 < t) :
      Function.Surjective (fun x => σ (i o) x t) ∧
      ∀ x y, dist (σ (i o) x t) (σ (i o) y t) = t * dist x y := by
    apply ht.scale h hp
    · intro x y
      simpa only [mix,dist_self,mul_zero,zero_add] using hσ.conical (i o) x (i o) y _ hl
    · intro a b
      rw [hr _ t hl,hr _ t hl,hi _ _,hi _ _,horizontal hl]
    · intro a
      obtain ⟨b,hb⟩ := horizontal_onto hl hp a
      exact ⟨b,by rw [hr _ t hl,← hb]⟩
  exact ⟨hσ,fun t hl hp => (hc _ hl hp).1,fun t hl hp => (hc _ hl hp).2⟩

end Bic.Sector
