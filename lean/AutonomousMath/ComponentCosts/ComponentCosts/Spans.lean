import ComponentCosts.Basic

/-! Factoring a demand map through its allowed birth spaces. -/

namespace ComponentCosts.Slots

open Module
open scoped Classical

variable {K V W E I : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup E] [Module K V] [Module K W] [Module K E]

theorem factors_range (H : V →ₗ[K] W) (T : E →ₗ[K] W) :
    LinearMap.range T ≤ LinearMap.range H ↔ ∃ Y : E →ₗ[K] V, H.comp Y = T := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective H.rangeRestrict
      (LinearMap.range_rangeRestrict H)
    refine ⟨g.comp (T.codRestrict (LinearMap.range H) fun x => h ⟨x, rfl⟩), ?_⟩
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨T x, h ⟨x, rfl⟩⟩)
  · rintro ⟨Y, rfl⟩
    exact LinearMap.range_comp_le_range Y H

theorem factors_sum [Fintype I] (Z : I → V →ₗ[K] W) (T : E →ₗ[K] W) (s : Finset I) :
    LinearMap.range T ≤ ⨆ i ∈ s, LinearMap.range (Z i) ↔
      ∃ Y : I → E →ₗ[K] V, (∑ i ∈ s, (Z i).comp (Y i)) = T := by
  constructor
  · intro h
    let H : (I → V) →ₗ[K] W := ∑ i ∈ s, (Z i).comp (LinearMap.proj i)
    have eval (v : I → V) : H v = ∑ i ∈ s, Z i (v i) := by
      unfold H
      rw [LinearMap.sum_apply]
      rfl
    have le : (⨆ i ∈ s, LinearMap.range (Z i)) ≤ LinearMap.range H := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      rintro _ ⟨v, rfl⟩
      refine ⟨Pi.single i v, ?_⟩
      rw [eval, Finset.sum_eq_single_of_mem i hi]
      · rw [Pi.single_eq_same]
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, map_zero]
    obtain ⟨Y, hY⟩ := (factors_range H T).mp (h.trans le)
    refine ⟨fun i => (LinearMap.proj i).comp Y, ?_⟩
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact (eval (Y x)).symm.trans (LinearMap.congr_fun hY x)
  · rintro ⟨Y, rfl⟩
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i hi => ?_
    have le : LinearMap.range (Z i) ≤ ⨆ j ∈ s, LinearMap.range (Z j) :=
      le_iSup₂_of_le i hi le_rfl
    exact le ⟨Y i x, rfl⟩

end ComponentCosts.Slots
