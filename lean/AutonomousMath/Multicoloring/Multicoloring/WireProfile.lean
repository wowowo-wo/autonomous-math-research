import Multicoloring.WireOrder
import Multicoloring.WireProjective
import Multicoloring.WireContract

/-! The four-clique bound on the regular conflict graph. -/

namespace Multicoloring.Wiring

open Module
open scoped InnerProductSpace

variable {ι D : Type} {U : ι → Set ι} (w : Wiring U D)
  {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {d n : ℕ}

private def clique (j : D) : Fin 4 → Vertex D := ![a j false,c j 0,c j 1,c j 2]

private theorem clique_edge (j : D) {k l : Fin 4} (ne : k ≠ l) :
    clique j l ∈ w.adj (clique j k) := by
  fin_cases k <;> fin_cases l <;> first | exact (ne rfl).elim | exact Or.inl rfl |
    exact ⟨rfl,by decide⟩

private theorem four [Nonempty D] {S : Vertex D → Submodule K V}
    (fit : Fits (Single w.adj) d S) : 4*d ≤ finrank K V := by
  obtain ⟨j⟩ := ‹Nonempty D›
  let L := LinearMap.lsum K (fun i => ↥(S (clique j i))) K
    (fun i => (S (clique j i)).subtype)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    funext i
    apply Subtype.ext
    apply Submodule.disjoint_def.mp (fit.2 (clique j i) _ rfl) _ (x i).property
    change ∑ k, (x k).val = 0 at hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_zero_iff_eq_neg] at hx
    rw [hx]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro k hk
    have edge := w.clique_edge j (Ne.symm (Finset.mem_erase.mp hk).1)
    exact (le_iSup_of_le _ (le_iSup_of_le edge le_rfl) :
      S (clique j k) ≤ ⨆ z ∈ w.adj (clique j i), S z) (x k).property
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype] at le
  simpa [fit.1] using le

theorem lower [Nonempty D] [Finite D] (fit : BlockFit K w.adj d n) : 4*d ≤ n := by
  obtain ⟨_,h⟩ := blockFit_iff.mp fit
  simpa using w.four h

theorem lower_ortho [Nonempty D] {k : Type} [RCLike k] (fit : Ortho k w.adj d n) :
    4*d ≤ n := by
  obtain ⟨_,_,_,_,_,dim,rank,orth⟩ := fit
  exact (w.four (of_orthogonality rank orth)).trans_eq dim

end Multicoloring.Wiring
