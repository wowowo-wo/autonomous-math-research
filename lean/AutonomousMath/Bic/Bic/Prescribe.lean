import Bic.Centers
import Bic.Minimal
import Bic.FromPoint
import Bic.Extend

/-! # Prescribing compatible geodesics on a hyperconvex space -/
open Set
namespace Bic
variable {X : Type*} [MetricSpace X]

theorem step (h : Hyper X) (C : Set (ℝ → X)) (hC : Compatible C) : Step C := by
  intro x y
  obtain ⟨A, hA, hmin⟩ := minimal_good h hC x y
  exact of_singletons hC hA (singletons h hC hA hmin)

theorem extension (h : Hyper X) {C : Set (ℝ → X)} (hC : Compatible C) :
    ∃ σ : X → X → ℝ → X, ExtendsBicombing C σ :=
  extend_of_step (step h) hC

theorem existence (h : Hyper X) :
    ∃ σ : X → X → ℝ → X, ExtendsBicombing (Set.range fun x : X => fun _ : ℝ => x) σ := by
  apply extension h
  refine ⟨fun x => ⟨x,rfl⟩, ?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a ha b hb u hu v hv t ht
  exact (mix_same _ _).symm.le

end Bic
