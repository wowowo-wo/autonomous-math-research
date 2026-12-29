import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Finset.Powerset

/-! Grouping the multiplicities of sign characters by their block cardinalities. -/

namespace RankFour.Signed

open Finset

variable {ι : Type} [Fintype ι] (b : ι → ℕ)

private noncomputable def blocks :
    (∀ i, Finset (Fin (b i))) ≃ Finset (Σ i, Fin (b i)) where
  toFun := univ.sigma
  invFun T i := T.preimage (@Sigma.mk ι (fun j => Fin (b j)) i) sigma_mk_injective.injOn
  left_inv t := by
    funext i
    ext j
    simp
  right_inv T := by
    ext ⟨i,j⟩
    simp

private theorem map_blocks
    (t u : ∀ i, Finset (Fin (b i))) (h : ∀ i, (t i).card = (u i).card) :
    ∃ p : ∀ i, Equiv.Perm (Fin (b i)),
      (blocks b t).map (Equiv.sigmaCongrRight p).toEmbedding = blocks b u := by
  choose p hp using fun i => Equiv.Perm.exists_map_finset_eq (t i) (u i) (h i)
  refine ⟨p, ?_⟩
  ext ⟨i,j⟩
  rw [mem_map_equiv]
  change (⟨i, (p i).symm j⟩ : Σ i, Fin (b i)) ∈ univ.sigma t ↔
    (⟨i, j⟩ : Σ i, Fin (b i)) ∈ univ.sigma u
  simp only [mem_sigma, mem_univ, true_and, ← hp, mem_map_equiv]

/-- Block permutations preserve each multiplicity. If only odd characters
contribute, their total multiplicity belongs to the additive monoid generated
by the odd-index binomial coefficients of the individual block sizes. -/
theorem orbit_sum (S : AddSubmonoid ℕ)
    (h : ∀ i k, Odd k → (b i).choose k ∈ S)
    (f : Finset (Σ i, Fin (b i)) → ℕ) (he : ∀ T, ¬Odd T.card → f T = 0)
    (hp : ∀ (p : ∀ i, Equiv.Perm (Fin (b i))) T,
      f (T.map (Equiv.sigmaCongrRight p).toEmbedding) = f T) : (∑ T, f T) ∈ S := by
  classical
  let sizes (t : ∀ i, Finset (Fin (b i))) := fun i => (t i).card
  rw [← (blocks b).sum_comp f,
    ← sum_fiberwise_of_maps_to (s := univ) (fun _ => mem_image_of_mem sizes)]
  apply S.sum_mem
  intro k hk
  obtain ⟨t, _, rfl⟩ := mem_image.mp hk
  have const : ∀ u ∈ univ.filter (fun u => sizes u = sizes t),
      f (blocks b u) = f (blocks b t) := by
    intro u hu
    obtain ⟨p, ep⟩ := map_blocks b t u
      (fun i => (congrFun (mem_filter.mp hu).2 i).symm)
    rw [← ep, hp]
  rw [sum_const_nat const]
  by_cases ho : Odd (blocks b t).card
  · have hi : ∃ i, Odd (t i).card := by
      by_contra! hn
      apply Nat.not_odd_iff_even.mpr _ ho
      change Even (univ.sigma t).card
      rw [card_sigma]
      exact even_sum _ fun i _ => hn i
    obtain ⟨i, hi⟩ := hi
    have fiber : univ.filter (fun u => sizes u = sizes t) =
        Fintype.piFinset (fun i => univ.powersetCard (t i).card :
          ∀ i, Finset (Finset (Fin (b i)))) := by
      ext u
      simp [sizes, funext_iff]
    rw [fiber, Fintype.card_piFinset]
    simp only [card_powersetCard, card_univ, Fintype.card_fin]
    obtain ⟨q, hq⟩ := dvd_prod_of_mem (fun j => (b j).choose (t j).card) (mem_univ i)
    rw [hq, mul_assoc, mul_comm]
    simpa [nsmul_eq_mul] using S.nsmul_mem (h i _ hi) (q * f (blocks b t))
  · rw [he _ ho, mul_zero]
    exact S.zero_mem

end RankFour.Signed
