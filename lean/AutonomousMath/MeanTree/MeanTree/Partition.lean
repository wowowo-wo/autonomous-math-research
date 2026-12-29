import MeanTree.Sample

/-! # A partition into cells of controlled mass and mean row distance -/

namespace MeanTree
open Finset Greedy
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {w R : X → ℝ} {s : Kernel X} {b : ℝ} {k : ℕ}

/-- Select a point of minimum radius, then discard the points it covers.
Each remaining center is farther than twice either radius. -/
private theorem packing (w : X → ℝ) (s : Kernel X) (hr : ∀ x, 0 ≤ R x) (A : Finset X) :
    ∃ C ⊆ A, (∀ i ∈ C, ∀ j ∈ C, i ≠ j → 2 * R i < Q w s i j) ∧
      ∀ x ∈ A, ∃ c ∈ C, Q w s x c ≤ 2 * R x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨c,hc,least⟩ := A.exists_min_image R ha
      let B := A.filter fun x => 2 * R x < Q w s x c
      have sub : B ⊂ A := by
        refine ⟨filter_subset _ _,fun h => ?_⟩
        have high := (mem_filter.mp (h hc)).2
        have zero : Q w s c c = 0 := by simp [Q]
        linarith [hr c]
      obtain ⟨C,hC,sep,cov⟩ := ih B sub
      refine ⟨insert c C,insert_subset hc (hC.trans sub.1),?_,?_⟩
      · intro i hi j hj ne
        rcases mem_insert.mp hi with rfl | h
        · have hj' := mem_of_mem_insert_of_ne hj ne.symm
          obtain ⟨hA,far⟩ := mem_filter.mp (hC hj')
          rw [row_swap]
          linarith [least j hA]
        · rcases mem_insert.mp hj with rfl | h'
          · exact (mem_filter.mp (hC h)).2
          · exact sep i h j h' ne
      · intro x hx
        by_cases low : Q w s x c ≤ 2 * R x
        · exact ⟨c,mem_insert_self _ _,low⟩
        obtain ⟨p,hp,close⟩ := cov x (mem_filter.mpr ⟨hx,lt_of_not_ge low⟩)
        exact ⟨p,mem_insert_of_mem hp,close⟩
    · rw [not_nonempty_iff_eq_empty.mp ha]
      exact ⟨∅,Subset.rfl,by simp,by simp⟩

private theorem assignment (hw : Prob w) (r : Radii w s b k R) :
    ∃ C : Finset X, ∃ f : X → C, (∀ i, 1 ≤ 2 * (k : ℝ) * mass w f i) ∧
      ∀ x, Q w s x (f x).val ≤ 2 * R x := by
  obtain ⟨C,_,sep,cov⟩ := packing w s r.nn univ
  have nearest (x : X) : ∃ i : C, ∀ j : C, Q w s x i.val ≤ Q w s x j.val := by
    obtain ⟨c,hc,_⟩ := cov x (mem_univ _)
    obtain ⟨i,hi,least⟩ := C.exists_min_image (Q w s x) ⟨c,hc⟩
    exact ⟨⟨i,hi⟩,fun j => least _ j.property⟩
  choose f hf using nearest
  refine ⟨C,f,?_,?_⟩
  · intro i
    apply le_trans (r.heavy i.val)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold mass
    refine sum_le_sum fun x _ => ?_
    by_cases close : Q w s i.val x ≤ R i.val
    · have eq : f x = i := by
        by_contra ne
        have far := sep i.val i.property (f x).val (f x).property
          (fun e => ne (Subtype.ext e.symm))
        have near := hf x i
        rw [row_swap w s x i.val] at near
        linarith [row_triangle hw s i.val x (f x).val]
      rw [ite_eq_left close,ite_eq_left eq]
    · rw [ite_eq_right close]
      split
      · exact hw.nn _
      · exact le_rfl
  · intro x
    obtain ⟨c,hc,close⟩ := cov x (mem_univ _)
    exact (hf x ⟨c,hc⟩).trans close

/-- A finite partition with mass at least 1/(2k) per cell and a bound
on the average distance from each row to the center of its cell. -/
theorem partition (hw : Prob w) (hs : Similar s b) (hk : 1 ≤ k) :
    ∃ C : Finset X, ∃ f : X → C, (∀ i, 1 ≤ 2 * (k : ℝ) * mass w f i) ∧
      (∑ x, w x * Q w s x (f x).val) ≤
        12 * b / ((k : ℝ) + 1) + 12 * k * Hyp w s := by
  obtain ⟨R,r⟩ := choose_radii hw hs hk
  obtain ⟨C,f,heavy,close⟩ := assignment hw r
  refine ⟨C,f,heavy,?_⟩
  calc
    _ ≤ 2 * ∑ x, w x * R x := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (close x) (hw.nn x)
    _ ≤ 2 * (6 * b / ((k : ℝ) + 1) + 6 * k * Hyp w s) :=
      mul_le_mul_of_nonneg_left (mean_radius hw hs r) (by norm_num)
    _ = _ := by ring

end
end MeanTree
