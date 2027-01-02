import Bic.BasedPaths

/-! # Homeomorphism with the sphere by evaluation at time one -/
noncomputable section
open Set
namespace Bic.ExtendsBicombing
variable {X : Type*} [MetricSpace X] {σ : X → X → ℝ → X} {o : X}
  (h : ExtendsBicombing ∅ σ)

def evalOne (v : h.Rays o) : Metric.sphere o 1 :=
  ⟨v.val.val 1,(h.based v).norm 1 zero_le_one⟩

def ScalingRays (σ : X → X → ℝ → X) (o : X) : Prop :=
  ∀ z w, BasedRay σ o z → BasedRay σ o w → ∀ t : ℝ, 0 ≤ t →
      dist (z t) (w t) = t*dist (z 1) (w 1)

lemma eval_dist (hs : ScalingRays σ o) (v w : h.Rays o) (t : ℝ) :
    dist (v.val.val t) (w.val.val t) = max t 0 * dist (h.evalOne v) (h.evalOne w) := by
  rcases le_total 0 t with ht|ht
  · rw [max_eq_left ht]
    exact hs _ _ (h.based v) (h.based w) _ ht
  rw [h.negative v _ ht,h.negative w _ ht,dist_self,max_eq_right ht,zero_mul]

theorem eval_bijective (hs : ScalingRays σ o)
    (hr : ∀ x, dist x o = 1 → ∃ z, BasedRay σ o z ∧ z 1 = x) :
    Function.Bijective (h.evalOne (o := o)) := by
  constructor
  · intro v w he
    refine Subtype.ext (Subtype.ext (funext fun t => dist_eq_zero.mp ?_))
    rw [h.eval_dist hs,he,dist_self,mul_zero]
  · rintro ⟨x,hx⟩
    obtain ⟨_,hz,hz'⟩ := hr x hx
    obtain ⟨v,hv⟩ := h.from_based hz
    exact ⟨v,Subtype.ext ((hv 1 zero_le_one).trans hz')⟩

def evalHomeo (hs : ScalingRays σ o)
    (hr : ∀ x, dist x o = 1 → ∃ z, BasedRay σ o z ∧ z 1 = x) :
    h.Rays o ≃ₜ Metric.sphere o 1 := by
  let f := Equiv.ofBijective _ (h.eval_bijective hs hr)
  refine ⟨f,((h.comb.radial o).observe 1).continuous.subtype_mk _,?_⟩
  have hc : Continuous (fun x => (f.symm x).val.val) := by
    apply continuous_pi
    intro t
    apply LipschitzWith.continuous (K := ⟨max t 0,le_max_right _ _⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [h.eval_dist hs]
    change max t 0 * dist (f (f.symm x)) (f (f.symm y)) ≤ _
    rw [f.apply_symm_apply,f.apply_symm_apply]
    exact le_rfl
  exact (hc.subtype_mk (fun x => (f.symm x).val.property)).subtype_mk
    (fun x => (f.symm x).property)

end Bic.ExtendsBicombing
