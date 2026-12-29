import ComponentCosts.Timed

namespace ComponentCosts.Observations

open Slots
open scoped Classical

variable {X I : Type} [MetricSpace X] {m b : ℕ}
  (R : I → Set X) (loc : Fin m ≃ X × Fin b)
  (K : Type) [Field K] (d : ℕ)

/-- All coordinate blocks whose labels belong to the observed range. -/
def labels (i : I) : Submodule K (Fin m → Fin d → K) :=
  ⨆ u, ⨆ (_ : (loc u).1 ∈ R i),
    LinearMap.range (LinearMap.single K (fun _ : Fin m => Fin d → K) u)

omit [MetricSpace X] in
theorem labels_basis (p : X → I) (hp : ∀ x, R (p x) = {x}) :
    ∃ e : Module.Basis (Fin m × Fin d) K (Fin m → Fin d → K),
      ∀ i t, (0 : ℝ) ≤ t →
        generated R K (fun a : Fin m × Fin d => p (loc a.1).1)
          (fun _ => 0) e i t = labels R loc K d i := by
  let e := (Pi.basisFun K (Fin m × Fin d)).map (LinearEquiv.curry K K (Fin m) (Fin d))
  let L (u : Fin m) := LinearMap.single K (fun _ : Fin m => Fin d → K) u
  have col (u : Fin m) (v : Fin d) : e (u,v) = L u (Pi.basisFun K (Fin d) v) := by
    simp only [e, Module.Basis.map_apply, Pi.basisFun_apply]
    funext i j
    change (Pi.single (u,v) (1 : K) : Fin m × Fin d → K) (i,j) =
      (Pi.single u (Pi.single v (1 : K) : Fin d → K) : Fin m → Fin d → K) i j
    by_cases h : i = u
    · subst i
      simp [Pi.single_apply]
    · simp [h]
  refine ⟨e, ?_⟩
  intro i t ht
  apply le_antisymm
  · apply generated_le
    rintro ⟨u,v⟩ ⟨h,_⟩
    rw [hp, Set.singleton_subset_iff] at h
    rw [col]
    exact (le_iSup₂_of_le u h le_rfl :
      LinearMap.range (L u) ≤ labels R loc K d i) (LinearMap.mem_range_self _ _)
  · unfold labels
    refine iSup_le fun u => iSup_le fun hu => ?_
    change LinearMap.range (L u) ≤ _
    rw [← Submodule.map_top, ← (Pi.basisFun K (Fin d)).span_eq, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [← col]
    exact generator_mem R K _ _ e (u,v) i t
      ⟨by rw [hp, Set.singleton_subset_iff]; exact hu, ht⟩

theorem kernel_labels (i : I) (t : ℝ) : kernelAt R loc K d i t ≤ labels R loc K d i := by
  unfold kernelAt edgeSpan
  refine iSup_le fun e => iSup_le fun he => ?_
  rintro _ ⟨x, rfl⟩
  have mem (u : Fin m) (h : (loc u).1 ∈ R i) :
      LinearMap.single K (fun _ : Fin m => Fin d → K) u x ∈ labels R loc K d i :=
    (le_iSup₂_of_le u h le_rfl :
      LinearMap.range (LinearMap.single K (fun _ : Fin m => Fin d → K) u) ≤
        labels R loc K d i) (LinearMap.mem_range_self _ _)
  exact Submodule.sub_mem _ (mem e.1 he.1.1) (mem e.2 he.1.2.1)

theorem kernel_zero (i : I) : kernelAt R loc K d i 0 = ⊥ := by
  apply le_bot_iff.mp
  unfold kernelAt edgeSpan
  refine iSup_le fun e => iSup_le fun he => ?_
  have eq : e.1 = e.2 := loc.injective (Prod.ext (dist_le_zero.mp he.2) he.1.2.2)
  simp [difference, eq]

end ComponentCosts.Observations
