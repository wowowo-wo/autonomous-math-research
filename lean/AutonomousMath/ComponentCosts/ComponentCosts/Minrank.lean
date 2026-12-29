import ComponentCosts.Basic

namespace ComponentCosts

open Module
open scoped Classical

/-- A fitting endomorphism has identity diagonal blocks and vanishes on
the other messages unknown to each receiver. -/
def BlockFit (K : Type) [Field K] {ι : Type} [Finite ι] (U : ι → Set ι) (d r : ℕ) : Prop :=
  ∃ M : Module.End K (ι → Fin d → K),
    (∀ i x, M (Pi.single i x) i = x) ∧
    (∀ i j, j ∈ U i → ∀ x, M (Pi.single j x) i = 0) ∧
    finrank K (LinearMap.range M) ≤ r

variable {K : Type} [Field K] {ι : Type} [Finite ι] {U : ι → Set ι} {d r : ℕ}

theorem blockFit_iff :
    BlockFit K U d r ↔ ∃ V : ι → Submodule K (Fin r → K), Fits (Single U) d V := by
  let := Fintype.ofFinite ι
  constructor
  · rintro ⟨M, diag, off, bound⟩
    -- Embed the column space and extend the coordinate readouts to the ambient space.
    have dim : finrank K (LinearMap.range M) ≤ finrank K (Fin r → K) := by
      simpa using bound
    obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp dim
    obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    let C (i : ι) := e.comp (M.rangeRestrict.comp (LinearMap.single K (fun _ => Fin d → K) i))
    let D (i : ι) : (Fin r → K) →ₗ[K] Fin d → K :=
      (LinearMap.proj i).comp ((LinearMap.range M).subtype.comp g)
    have read (i j : ι) (x : Fin d → K) : D i (C j x) = M (Pi.single j x) i := by
      change (((g.comp e) (M.rangeRestrict (Pi.single j x))).val) i = _
      rw [hg]
      rfl
    have left (i : ι) (x : Fin d → K) : D i (C i x) = x := (read i i x).trans (diag i x)
    refine ⟨fun i => LinearMap.range (C i), ?_, ?_⟩
    · intro i
      have inj : Function.Injective (C i) := Function.LeftInverse.injective (left i)
      rw [LinearMap.finrank_range_of_inj inj, finrank_pi, Fintype.card_fin]
    · intro i T hT
      change T = U i at hT
      subst T
      have le : (⨆ j ∈ U i, LinearMap.range (C j)) ≤ LinearMap.ker (D i) := by
        refine iSup_le fun j => iSup_le fun hj => ?_
        rintro _ ⟨x, rfl⟩
        exact (read i j x).trans (off i j hj x)
      apply Submodule.disjoint_def.mpr
      rintro _ ⟨x, rfl⟩ hx
      have hz : D i (C i x) = 0 := le hx
      rw [left] at hz
      rw [hz, map_zero]
  · rintro ⟨V, dims, fits⟩
    let e (i : ι) : (Fin d → K) ≃ₗ[K] V i :=
      LinearEquiv.ofFinrankEq _ _ (by simp [dims])
    let C (i : ι) := (V i).subtype.comp (e i).toLinearMap
    let W (i : ι) := ⨆ j ∈ U i, V j
    -- Quotient out all interference before inverting each message map.
    have inv (i : ι) : ∃ D : (Fin r → K) →ₗ[K] Fin d → K,
        (∀ x, D (C i x) = x) ∧ (∀ y ∈ W i, D y = 0) := by
      have ker : LinearMap.ker ((W i).mkQ.comp (C i)) = ⊥ := by
        refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
        have mem : C i x ∈ W i := (Submodule.Quotient.mk_eq_zero _).mp hx
        have zero : C i x = 0 := Submodule.disjoint_def.mp
          (fits i (U i) rfl) _ (e i x).property mem
        apply (e i).injective
        rw [map_zero]
        exact Subtype.ext zero
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ ker
      refine ⟨g.comp (W i).mkQ, fun x => LinearMap.congr_fun hg x, ?_⟩
      intro y hy
      rw [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr hy, map_zero]
    choose D left kill using inv
    let enc := LinearMap.lsum K (fun _ : ι => Fin d → K) K C
    let dec := LinearMap.pi D
    have read (i j : ι) (x : Fin d → K) :
        (dec.comp enc) (Pi.single j x) i = D i (C j x) := by
      change D i (enc (Pi.single j x)) = _
      rw [show enc (Pi.single j x) = C j x from LinearMap.lsum_piSingle _ _ _ _ _ _]
    refine ⟨dec.comp enc, fun i x => (read i i x).trans (left i x), ?_, ?_⟩
    · intro i j hj x
      rw [read]
      exact kill i _ ((le_iSup₂_of_le j hj le_rfl : V j ≤ W i) (e j x).property)
    · have le := Submodule.finrank_mono (LinearMap.range_comp_le_range enc dec)
      exact le.trans ((LinearMap.finrank_range_le dec).trans (by simp))

end ComponentCosts
