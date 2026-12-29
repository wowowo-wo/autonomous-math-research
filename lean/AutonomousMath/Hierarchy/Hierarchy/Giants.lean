import Hierarchy.Sampling
import Hierarchy.Hit

/-!
# Three large components and two outgoing edges

An endpoint is outside the component of the common-label deletion
containing the large piece precisely when it cannot reach that piece.
This characterization lets us orient the pairs using routes alone.
-/

namespace Hierarchy

open Finset

variable {V : Type*} [DecidableEq V]

private theorem common_vertex {w : V → ℝ} {N A B C : Finset V}
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < price w N)
    (ha : A ⊆ N) (hb : B ⊆ N) (hc : C ⊆ N)
    (hA : 99 * price w N < 100 * price w A)
    (hB : 99 * price w N < 100 * price w B)
    (hC : 99 * price w N < 100 * price w C) :
    ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C := by
  have bound {T : Finset V} (ht : T ⊆ N) : price w T ≤ price w N :=
    sum_le_sum_of_subset_of_nonneg ht (fun x _ _ => hw x)
  have hmod : price w (A ∪ B) + price w (A ∩ B) = price w A + price w B :=
    sum_union_inter
  have hmeet : ¬ Disjoint (A ∩ B) C := by
    intro hd
    have he : price w ((A ∩ B) ∪ C) = price w (A ∩ B) + price w C := sum_union hd
    linarith only [hm, hA, hB, hC, hmod, he, bound (union_subset ha hb),
      bound (union_subset (inter_subset_left.trans ha : A ∩ B ⊆ N) hc)]
  obtain ⟨p, hp, hpC⟩ := not_disjoint_iff.mp hmeet
  exact ⟨p, (mem_inter.mp hp).1, (mem_inter.mp hp).2, hpC⟩

/-- The four-row configuration is impossible. The indices are distinct where
required but the map from indices to rows need not be injective. -/
theorem four_blocked (G : SimpleGraph V) (N : Finset V) (w : V → ℝ)
    (r : Fin 4 → V) (L : V → Finset V) (R C : V → V → Finset V)
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < price w N)
    (hR : ∀ i j, i ≠ j → R (r i) (r j) = R (r j) (r i))
    (hC : ∀ i j, i ≠ j → C (r i) (r j) = C (r j) (r i))
    (hpiece : ∀ i j, i ≠ j → Piece G (N \ R (r i) (r j)) (C (r i) (r j)))
    (hlarge : ∀ i j, i ≠ j → 99 * price w N < 100 * price w (C (r i) (r j)))
    (hcommon : ∀ i j, i ≠ j → N ∩ (L (r i) ∩ L (r j)) ⊆ R (r i) (r j))
    (hsep : ∀ i j, i ≠ j → ¬ Route G (N \ (L (r i) ∩ L (r j))) (r i) (r j))
    (hlink : ∀ i j, i ≠ j → ∀ p ∈ N \ R (r i) (r j), p ∈ L (r i) →
      Route G (N \ L (r j)) p (r i))
    (hinside : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → r k ∈ C (r i) (r j)) : False := by
  have join (i j) (hij : i ≠ j) (p) (hp : p ∈ C (r i) (r j))
      (q) (hq : q ∈ C (r i) (r j)) :
      Route G (N \ (L (r i) ∩ L (r j))) p q := by
    refine ((hpiece i j hij).joined p hp q hq).mono ?_
    intro v hv
    obtain ⟨hvN, hvR⟩ := mem_sdiff.mp ((hpiece i j hij).sub hv)
    exact mem_sdiff.mpr ⟨hvN, fun h => hvR (hcommon i j hij (mem_inter.mpr ⟨hvN, h⟩))⟩
  let arrow (i j : Fin 4) := ∀ p ∈ C (r i) (r j),
    ¬ Route G (N \ (L (r i) ∩ L (r j))) (r i) p
  have orient (i j) (hij : i ≠ j) : arrow i j ∨ arrow j i := by
    by_cases h : arrow i j
    · exact .inl h
    · unfold arrow at h
      push Not at h
      obtain ⟨p, hp, hip⟩ := h
      refine .inr fun q hq hjq => hsep i j hij ?_
      rw [hC j i hij.symm] at hq
      rw [inter_comm] at hjq
      exact (hip.trans (join i j hij p hp q hq)).trans hjq.symm
  obtain ⟨i, j, k, hij, hik, hjk, aij, aik⟩ := two_outgoing arrow orient
  obtain ⟨p, hpij, hpik, hpjk⟩ := common_vertex hw hm
    ((hpiece i j hij).sub.trans sdiff_subset) ((hpiece i k hik).sub.trans sdiff_subset)
    ((hpiece j k hjk).sub.trans sdiff_subset)
    (hlarge i j hij) (hlarge i k hik) (hlarge j k hjk)
  have hip := ((hpiece j k hjk).joined (r i) (hinside j k i hjk hij.symm hik.symm)
    p hpjk).mono (hpiece j k hjk).sub
  have hkp := join i j hij (r k) (hinside i j k hij hik hjk) p hpij
  have hjp := join i k hik (r j) (hinside i k j hik hij hjk.symm) p hpik
  refine hit_contradiction (L := L) (Subset.refl N) (Subset.refl N) hip
    (aij p hpij) (aik p hpik) hkp hjp ?_ ?_
  · intro v hv hvr hvl
    exact (hlink j k hjk v (mem_sdiff.mpr ⟨hv, hvr⟩) hvl).symm
  · intro v hv hvr hvl
    rw [hR j k hjk] at hvr
    exact (hlink k j hjk.symm v (mem_sdiff.mpr ⟨hv, hvr⟩) hvl).symm

end Hierarchy
