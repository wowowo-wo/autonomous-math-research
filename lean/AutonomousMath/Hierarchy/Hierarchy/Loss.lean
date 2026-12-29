import Hierarchy.Rows
/-! Testing each row's lost entries as a single deletion. -/
namespace Hierarchy
open Finset
variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) (L : V → Finset V) (N W : Finset V)

noncomputable def lost (x : V) := kept G L N x \ cell G W x
noncomputable def testSet (z : V) := W ∩ lost G L N W z
noncomputable def second (y z : V) := lost G L W (W \ testSet G L N W z) y
noncomputable def cut (y z : V) :=
  (lost G L N W y ∪ second G L N W y z) ∪ (lost G L N W z ∪ second G L N W z y)

theorem cut_comm (y z : V) : cut G L N W y z = cut G L N W z y := union_comm _ _

variable {N W} {y z : V}

omit [DecidableEq V] in
theorem cell_full (h : Together G N) (hy : y ∈ N) : cell G N y = N :=
  Subset.antisymm (cell_sub _ _ _) fun i hi => cell_mem.mpr (h y hy i hi)

theorem cut_link (h : Together G N) (s : W ⊆ N) (hy : y ∈ N) (hz : z ∈ N)
    (d : Disjoint (cell G W y) (cell G W z)) :
    ∀ i ∈ N \ cut G L N W y z, i ∈ L y → Route G (N \ L z) i y := by
  intro i hi a
  obtain ⟨hn,hb⟩ := mem_sdiff.mp hi
  have hn1 : i ∉ lost G L N W y := fun h1 => hb (mem_union_left _ (mem_union_left _ h1))
  have hn2 : i ∉ second G L N W y z := fun h2 => hb (mem_union_left _ (mem_union_right _ h2))
  have hiw : i ∈ cell G W y := by
    by_contra hh
    exact hn1 (mem_sdiff.mpr ⟨mem_inter.mpr ⟨a, by rwa [cell_full G h hy]⟩,hh⟩)
  have path : Route G (W \ testSet G L N W z) y i := by
    apply cell_mem.mp
    by_contra hh
    exact hn2 (mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,hiw⟩,hh⟩)
  have piece := cell_piece G (cell_mem.mp hiw).left
  apply Route.symm
  apply follow_in_piece piece.closed (cell_mem.mpr (.start (cell_mem.mp hiw).left))
    path sdiff_subset
  intro v hv hvy
  obtain ⟨hw,ht⟩ := mem_sdiff.mp hv
  refine mem_sdiff.mpr ⟨s hw, fun b => ht (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨?_,
    disjoint_left.mp d hvy⟩⟩)⟩
  exact mem_inter.mpr ⟨b, by rw [cell_full G h hz]; exact s hw⟩

variable (w c : V → ℝ)
theorem sum_lost {A B : Finset V} (s : A ⊆ B) (t : B ⊆ N) :
    ∑ x ∈ N, w x * price c (lost G L B A x) = mass G L w c B - mass G L w c A := by
  rw [mass_extend G L w c t, mass_extend G L w c (s.trans t), ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub]
  congr 1
  have e : lost G L B A i = kept G L B i \ kept G L A i := by
    ext v
    simp only [lost, kept, mem_sdiff, mem_inter]
    tauto
  rw [e]
  exact sum_sdiff_eq_sub (inter_subset_inter (Subset.refl _) (cell_mono s G i))

theorem test_loss (hs : Stable G L w c N W) (s : W ⊆ N)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (z : V) :
    (∑ y ∈ N, w y * price c (second G L N W y z)) ≤ price w N * price c (lost G L N W z) := by
  unfold second
  rw [sum_lost G L w c sdiff_subset s]
  have admissible : Test G L W (testSet G L N W z) := by
    refine ⟨z,fun i hi => (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hi).2).1).1,?_⟩
    intro i hi j hj p
    obtain ⟨a,b⟩ := mem_sdiff.mp (mem_inter.mp hi).2
    have r := cell_mem.mp (mem_inter.mp a).2
    exact mem_inter.mpr ⟨p.right,mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨hj,cell_mem.mpr (r.trans (p.mono s))⟩,
        fun h => b (cell_mem.mpr ((cell_mem.mp h).trans p.symm))⟩⟩
  exact (hs _ inter_subset_left admissible).trans
    (mul_le_mul_of_nonneg_left (price_mono hc inter_subset_right) (price_nn hw _))

end Hierarchy
