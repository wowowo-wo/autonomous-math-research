import Hierarchy.Loss
/-! A separator computable before the residual set is known. -/
namespace Hierarchy
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : V → Finset V)
variable (N : Finset V)

noncomputable def blocked (y z : V) := (N ∩ L y) \ cell G (N \ L z) y

noncomputable def barrier (y z : V) := blocked G L N y z ∪ blocked G L N z y

theorem barrier_comm (y z : V) :
    barrier G L N y z = barrier G L N z y := union_comm _ _

theorem barrier_sub (y z : V) : barrier G L N y z ⊆ N :=
  union_subset (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_left)

theorem barrier_covers (y z : V) : N ∩ (L y ∩ L z) ⊆ barrier G L N y z := by
  intro v hv
  obtain ⟨h,hl⟩ := mem_inter.mp hv
  obtain ⟨hy,hz⟩ := mem_inter.mp hl
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hy⟩,
    fun t => (mem_sdiff.mp (cell_mem.mp t).right).2 hz⟩)

theorem barrier_link (y z : V) :
    ∀ i ∈ N \ barrier G L N y z, i ∈ L y → Route G (N \ L z) i y := by
  intro v hv hy
  obtain ⟨hn,hb⟩ := mem_sdiff.mp hv
  apply Route.symm
  apply cell_mem.mp
  by_contra hp
  exact hb (mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hn,hy⟩,hp⟩))

variable {N} {W : Finset V} {y z : V}

theorem barrier_bound (h : Together G N) (s : W ⊆ N) (hy : y ∈ N) (hz : z ∈ N)
    (d : Disjoint (cell G W y) (cell G W z)) :
    barrier G L N y z ⊆ cut G L N W y z := by
  have part {a b} (ha : a ∈ N) (hb : b ∈ N)
      (hd : Disjoint (cell G W a) (cell G W b)) :
      blocked G L N a b ⊆ cut G L N W a b := by
    intro v hv
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hv
    obtain ⟨hvN,hvL⟩ := mem_inter.mp hi
    by_contra ht
    exact hn (cell_mem.mpr (cut_link G L h s ha hb hd v (mem_sdiff.mpr ⟨hvN,ht⟩) hvL).symm)
  exact union_subset (part hy hz d) (by rw [cut_comm]; exact part hz hy d.symm)

end Hierarchy
