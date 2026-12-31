import Rips.Persistence

namespace Rips.Lower
noncomputable section

/-- A functor on face inclusions that inverts inclusions admitting
a simplicial retraction up to a chain of contiguities. -/
structure FaceTheory (X K : Type) [Fintype X] [Field K] where
  obj : Finset (Finset X) → Type
  [add : ∀ S, AddCommGroup (obj S)]
  [mod : ∀ S, Module K (obj S)]
  inc : ∀ {S T}, S ⊆ T → obj S →ₗ[K] obj T
  refl : ∀ S, inc (Finset.Subset.refl S) = LinearMap.id
  trans : ∀ {S T U} (a : S ⊆ T) (b : T ⊆ U) (x : obj S), inc b (inc a x) = inc (a.trans b) x
  iso : ∀ {S T : Finset (Finset X)} {p : X → X} (h : Retracts S T p),
    Function.Bijective (inc h.sub)

attribute [instance] FaceTheory.add FaceTheory.mod

namespace FaceTheory
variable {X K : Type} [Fintype X] [Field K]
    (D : FaceTheory X K) {A H J : ℝ → Finset (Finset X)}

abbrev diagram (h : Monotone A) : Persistence K where
  obj t := D.obj (A t)
  map _ e := D.inc (h e)
  refl _ _ := D.refl _
  trans _ _ _ := LinearMap.ext (D.trans _ _)

variable [MetricSpace X] {S : Finset (Finset X)} {c : ℝ}

def compare (a : Approximation X A H S c) (t : ℝ) : D.obj (A t) ≃ₗ[K] D.obj (H t) :=
  LinearEquiv.ofBijective (D.inc (a.sub t)) (by
    obtain ⟨p,h⟩ := a.retract t
    exact D.iso h)

theorem transfer (a : Approximation X A H S c) (j : Monotone J) (h : interleaves J H c) :
    Nonempty (Interleaving (D.diagram a.inc) (D.diagram j) c) := by
  let e := D.compare a
  have cancel (t : ℝ) (x : D.obj (H t)) : D.inc (a.sub t) ((e t).symm x) = x :=
    (e t).apply_symm_apply x
  refine ⟨{ one := a.one
            f := fun t ht => D.inc ((a.sub t).trans (h t ht).2)
            g := fun t ht => (e (c*t)).symm.toLinearMap.comp (D.inc (h t ht).1)
            natural_f := ?_
            natural_g := ?_
            gf := ?_
            fg := ?_ }⟩
  · intro s t hs st
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,D.trans]
  · intro s t hs st
    apply LinearMap.ext
    intro x
    apply (e (c*t)).injective
    change D.inc (a.sub _) _ = D.inc (a.sub _) _
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,cancel,D.trans]
    rw [← D.trans (a.sub (c*s)) (a.grow (mul_le_mul_of_nonneg_left st
      (zero_le_one.trans a.one))),cancel,D.trans]
  · intro t ht
    apply LinearMap.ext
    intro x
    apply (e (c*(c*t))).injective
    change D.inc (a.sub _) _ = D.inc (a.sub _) _
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,cancel,D.trans]
  · intro t ht
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [← D.trans (a.sub (c*t)) (h _ (mul_nonneg (zero_le_one.trans a.one) ht)).2,cancel,D.trans]

end FaceTheory
theorem upper_transfer (X : Type) [Fintype X] [MetricSpace X] [Nonempty X] :
    ∃ A H S, ∃ h : Approximation X A H S (factor (Fintype.card X)),
      ∀ (K : Type) [Field K] (D : FaceTheory X K),
        Nonempty (Interleaving (D.diagram h.inc) (D.diagram (vr_mono X))
          (factor (Fintype.card X))) ∧
        Nonempty (Interleaving (D.diagram h.inc) (D.diagram (intrinsic_mono X))
          (factor (Fintype.card X))) := by
  obtain ⟨A,H,S,h⟩ := approximation X
  exact ⟨A,H,S,h,fun _ _ D => ⟨D.transfer h _ h.rips,D.transfer h _ h.cech⟩⟩

end
end Rips.Lower
