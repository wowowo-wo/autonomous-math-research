import ComponentCosts.Minrank

namespace ComponentCosts.Budget

open Module
open scoped Classical

def Factors (K : Type) [Field K] {ι : Type} (U : ι → Set ι) (a b d : ℕ) : Prop :=
  ∃ (C : ι → (Fin b → Fin d → K) →ₗ[K] (Fin a → Fin d → K))
    (D : ι → (Fin a → Fin d → K) →ₗ[K] (Fin b → Fin d → K)),
    (∀ i, (D i).comp (C i) = LinearMap.id) ∧
    (∀ i j, j ∈ U i → (D i).comp (C j) = 0)

private theorem block_dim (K : Type) [Field K] (a d : ℕ) :
    finrank K (Fin a → Fin d → K) = a*d := by
  rw [finrank_pi_fintype]
  simp

theorem factors_iff {K : Type} [Field K] {ι : Type} [Finite ι] {U : ι → Set ι}
    {a b d : ℕ} : Factors K U a b d ↔ BlockFit K U (b*d) (a*d) := by
  let := Fintype.ofFinite ι
  let u : (Fin (b*d) → K) ≃ₗ[K] (Fin b → Fin d → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [block_dim, finrank_pi, Fintype.card_fin])
  constructor
  · rintro ⟨C, D, diag, off⟩
    let P (i : ι) := (C i).comp u.toLinearMap
    let Q (i : ι) := u.symm.toLinearMap.comp (D i)
    let enc := LinearMap.lsum K (fun _ : ι => Fin (b*d) → K) K P
    let dec := LinearMap.pi Q
    have read (i j : ι) (x : Fin (b*d) → K) :
        (dec.comp enc) (Pi.single j x) i = u.symm (((D i).comp (C j)) (u x)) := by
      change Q i (enc (Pi.single j x)) = _
      have hx : enc (Pi.single j x) = P j x := LinearMap.lsum_piSingle _ _ _ _ _ _
      exact congrArg (Q i) hx
    refine ⟨dec.comp enc, ?_, ?_, ?_⟩
    · intro i x
      rw [read, diag, LinearMap.id_apply, u.symm_apply_apply]
    · intro i j hj x
      rw [read, off i j hj, LinearMap.zero_apply, map_zero]
    · have le := Submodule.finrank_mono (LinearMap.range_comp_le_range enc dec)
      exact le.trans ((LinearMap.finrank_range_le dec).trans (block_dim K a d).le)
  · rintro ⟨M, diag, off, bound⟩
    have dim : finrank K (LinearMap.range M) ≤ finrank K (Fin a → Fin d → K) := by
      rw [block_dim]
      exact bound
    obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp dim
    obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    let P (i : ι) :=
      e.comp (M.rangeRestrict.comp (LinearMap.single K (fun _ => Fin (b*d) → K) i))
    let Q (i : ι) : (Fin a → Fin d → K) →ₗ[K] Fin (b*d) → K :=
      (LinearMap.proj i).comp ((LinearMap.range M).subtype.comp g)
    have read (i j : ι) (x : Fin (b*d) → K) : Q i (P j x) = M (Pi.single j x) i := by
      change (((g.comp e) (M.rangeRestrict (Pi.single j x))).val) i = _
      rw [hg]
      rfl
    refine ⟨fun i => (P i).comp u.symm.toLinearMap,
      fun i => u.toLinearMap.comp (Q i), ?_, ?_⟩
    · intro i
      apply LinearMap.ext
      intro x
      change u (Q i (P i (u.symm x))) = x
      rw [read, diag, u.apply_symm_apply]
    · intro i j hj
      apply LinearMap.ext
      intro x
      change u (Q i (P j (u.symm x))) = 0
      rw [read, off i j hj, map_zero]

end ComponentCosts.Budget
