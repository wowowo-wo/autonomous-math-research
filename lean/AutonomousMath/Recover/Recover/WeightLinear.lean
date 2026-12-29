import Recover.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A finite mixture of linear models

The rank used here is the number of free parameters after imposing the
coordinate equations known on the current version space. A model may have
redundant parameters and the same table can occur in multiple models.
-/

namespace Recover
open Finset Module
open scoped Classical

namespace LinearWeight

variable {X : Type} {k : ℕ} (L : (Fin k → ℝ) →ₗ[ℝ] Table X)
    {S T : Domain X} {x y : X} {c q : ℝ}

/-- Perturbations preserving all coordinates already known. -/
private def directions (S : Domain X) : Submodule ℝ (Fin k → ℝ) where
  carrier := {u | ∀ x y, Known S x y → L u x y = 0}
  add_mem' := by
    intro u v hu hv x y fixed
    simp only [map_add, Pi.add_apply, hu _ _ fixed, hv _ _ fixed, add_zero]
  zero_mem' := by
    intro x y _
    simp
  smul_mem' := by
    intro a u hu x y fixed
    simp only [map_smul, Pi.smul_apply, hu _ _ fixed, smul_zero]

private theorem restrictive (sub : T ⊆ S) : directions L T ≤ directions L S := by
  intro u hu x y fixed
  exact hu _ _ (fixed.mono sub)

/-- If both answers occur in this model, their parameter difference
belongs to the old subspace and does not survive either new equation. -/
private theorem rank_step {d e : Table X} {u v : Fin k → ℝ}
    (hu : L u ∈ ask S x y d) (hv : L v ∈ ask S x y e) (diff : d x y ≠ e x y) :
    finrank ℝ (directions L (ask S x y e)) < finrank ℝ (directions L S) := by
  have prior : u - v ∈ directions L S := by
    intro i j fixed
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, fixed _ hu.1 _ hv.1, sub_self]
  by_contra! h
  have eq := Submodule.eq_of_le_of_finrank_le (restrictive L ask_sub) h
  rw [← eq] at prior
  have gone := prior x y known_ask
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, hu.2, hv.2] at gone
  exact diff (sub_eq_zero.mp gone)

private noncomputable def piece (c q : ℝ) (S : Domain X) : ℝ :=
  if ∃ u, L u ∈ S then q * c ^ finrank ℝ (directions L S) else 0

private theorem piece_nonneg (hc : 1 ≤ c) (hq : 0 < q) (S : Domain X) :
    0 ≤ piece L c q S := by
  have cp : 0 < c := by linarith
  unfold piece
  split <;> positivity

private theorem piece_bound (hc : 1 ≤ c) (hq : 0 < q) (S : Domain X) :
    piece L c q S ≤ q * c ^ k := by
  have dim : finrank ℝ (directions L S) ≤ k := by
    simpa using (directions L S).finrank_le
  unfold piece
  split
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc dim) hq.le
  · have cp : 0 < c := by linarith
    positivity

private theorem piece_floor (hc : 1 ≤ c) (hq : 0 < q) (v : Fin k → ℝ) :
    q ≤ piece L c q {L v} := by
  rw [piece, ite_eq_left (show ∃ u, L u ∈ ({L v} : Domain X) from ⟨v, rfl⟩)]
  exact le_mul_of_one_le_right hq.le (one_le_pow₀ hc)

private theorem piece_mono (hc : 1 ≤ c) (hq : 0 < q) (sub : T ⊆ S) :
    piece L c q T ≤ piece L c q S := by
  by_cases hit : ∃ v, L v ∈ T
  · have old : ∃ v, L v ∈ S := hit.imp fun _ hv => sub hv
    rw [piece, piece, ite_eq_left hit, ite_eq_left old]
    apply mul_le_mul_of_nonneg_left _ hq.le
    exact pow_le_pow_right₀ hc (Submodule.finrank_mono (restrictive L sub))
  · rw [piece, ite_eq_right hit]
    exact piece_nonneg L hc hq S

private theorem piece_split (hc : 1 ≤ c) (hq : 0 < q) (S : Domain X)
    (x y : X) (d e : Table X) (diff : d x y ≠ e x y) :
    piece L c q (ask S x y d) + piece L c q (ask S x y e) ≤
      (1 + 1/c) * piece L c q S := by
  have cp : 0 < c := by linarith
  rw [add_mul, one_mul]
  have positive : 0 ≤ 1/c * piece L c q S :=
    mul_nonneg (by positivity) (piece_nonneg L hc hq S)
  by_cases hit : ∃ u, L u ∈ ask S x y d
  · apply add_le_add (piece_mono L hc hq ask_sub)
    by_cases other : ∃ v, L v ∈ ask S x y e
    · obtain ⟨u, hu⟩ := hit
      obtain ⟨v, hv⟩ := other
      have old : ∃ w, L w ∈ S := ⟨u, hu.1⟩
      rw [piece, piece, ite_eq_left (show ∃ w, L w ∈ ask S x y e from ⟨v, hv⟩),
        ite_eq_left old, div_mul_eq_mul_div, one_mul]
      apply (le_div_iff₀ cp).mpr
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (rank_step L hu hv diff)) hq.le
    · rw [piece, ite_eq_right other]
      exact positive
  · rw [piece, ite_eq_right hit, zero_add]
    exact (piece_mono L hc hq ask_sub).trans (le_add_of_nonneg_right positive)

end LinearWeight

open LinearWeight

/-- A finite collection of linear descriptions gives one mass valid for
the whole domain. Each description supplies its own lower bound on the
mass of every table in its image. -/
theorem linear_mass {X I : Type} [Fintype I] {U : Domain X} {A : ℕ}
    (ha : 2 ≤ A) (k : I → ℕ) (L : ∀ i, (Fin (k i) → ℝ) →ₗ[ℝ] Table X)
    (q : I → ℝ) (pq : ∀ i, 0 < q i)
    (total : ∑ i, q i * (4*(A:ℝ))^(k i) ≤ 1)
    (cover : ∀ d ∈ U, ∃ i v, L i v = d) :
    ∃ W : Mass U A, ∀ i v, q i ≤ W.w {L i v} := by
  let c := 4*(A:ℝ)
  have hc : 1 ≤ c := by
    have : 2 ≤ (A:ℝ) := by exact_mod_cast ha
    dsimp [c]
    linarith
  let w (S : Domain X) := ∑ i, piece (L i) c (q i) S
  have mono {S T : Domain X} (sub : T ⊆ S) : w T ≤ w S :=
    Finset.sum_le_sum (fun i _ => piece_mono (L i) hc (pq i) sub)
  have lower (i : I) (v : Fin (k i) → ℝ) : q i ≤ w {L i v} := by
    apply (piece_floor (L i) hc (pq i) v).trans
    exact Finset.single_le_sum (f := fun j => piece (L j) c (q j) {L i v})
      (fun j _ => piece_nonneg (L j) hc (pq j) _) (mem_univ i)
  refine ⟨⟨w, ?_, ?_, fun _ sub => mono sub, ?_⟩, lower⟩
  · intro S su ne
    obtain ⟨d, hd⟩ := ne
    obtain ⟨i, v, rfl⟩ := cover d (su hd)
    exact (pq i).trans_le ((lower i v).trans (mono (Set.singleton_subset_iff.mpr hd)))
  · intro S _
    exact le_trans (sum_le_sum fun i _ => piece_bound (L i) hc (pq i) S) total
  · intro S _ x y d _ e _ diff
    dsimp only [w]
    rw [← sum_add_distrib, Finset.mul_sum]
    exact sum_le_sum (fun i _ => piece_split (L i) hc (pq i) S x y d e diff)

end Recover
