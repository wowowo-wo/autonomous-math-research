import ComponentCosts.Basic

namespace ComponentCosts.Slots
open Module
open scoped Classical

variable {K V W I : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    [Fintype I]

/-- A shared domain can hold the prescribed image spaces in separate slots
exactly when their dimensions fit. No idempotence of the selectors is needed. -/
theorem slots_iff (U : I → Submodule K W) :
    (∑ i, finrank K (U i)) ≤ finrank K V ↔
      ∃ (Z : I → V →ₗ[K] W) (P : I → Module.End K V),
        (∀ i, LinearMap.range (Z i) = U i) ∧
        ∀ i j, (Z i).comp (P j) = if i = j then Z i else 0 := by
  have dim : finrank K (∀ i, U i) = ∑ i, finrank K (U i) := by rw [finrank_pi_fintype]
  rw [← dim]
  constructor
  · intro h
    obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp h
    obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    have left (x : ∀ i, U i) : g (e x) = x := LinearMap.congr_fun hg x
    let p (i : I) : (∀ j, U j) →ₗ[K] U i := LinearMap.proj i
    let Z (i : I) := (U i).subtype.comp ((p i).comp g)
    let select (j : I) : V →ₗ[K] (∀ i, U i) :=
      LinearMap.pi fun i => if i = j then (p i).comp g else 0
    refine ⟨Z, fun j => e.comp (select j), ?_, ?_⟩
    · intro i
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        exact (g v i).property
      · intro w hw
        let x : ∀ j, U j := Pi.single i ⟨w, hw⟩
        refine ⟨e x, ?_⟩
        change (g (e x) i).val = w
        rw [left]
        simp [x]
    · intro i j
      apply LinearMap.ext
      intro v
      change (g (e (select j v)) i).val = _
      rw [left]
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        simp only [select, LinearMap.pi_apply, ite_eq_left hij]
        rfl
      · rw [ite_eq_right hij]
        simp only [select, LinearMap.pi_apply, ite_eq_right hij]
        rfl
  · rintro ⟨Z, P, hr, hp⟩
    have mem (i : I) (v : V) : Z i v ∈ U i := by
      rw [← hr i]
      exact LinearMap.mem_range_self _ _
    let f : V →ₗ[K] (∀ i, U i) := LinearMap.pi fun i => (Z i).codRestrict _ (mem i)
    have hs : Function.Surjective f := by
      intro y
      have pre (i : I) : ∃ v, Z i v = (y i).val := by
        change (y i).val ∈ LinearMap.range (Z i)
        rw [hr]
        exact (y i).property
      choose v hv using pre
      refine ⟨∑ j, P j (v j), ?_⟩
      funext i
      apply Subtype.ext
      change Z i (∑ j, P j (v j)) = (y i).val
      rw [map_sum, Finset.sum_eq_single i]
      · change ((Z i).comp (P i)) (v i) = _
        rw [hp, ite_eq_left rfl, hv]
      · intro j _ hj
        change ((Z i).comp (P j)) (v j) = _
        rw [hp, ite_eq_right (Ne.symm hj), LinearMap.zero_apply]
      · simp
    have bound := LinearMap.finrank_range_le f
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at bound
    exact bound

end ComponentCosts.Slots
