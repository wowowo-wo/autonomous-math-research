import MeanTree.FitSums

/-! # Expanding a retained row

At a merge of similarity c the recursive fit has off-diagonal entries
at most c. Pull it back by the map sending the dropped index y to x,
truncate at c, and restore the diagonal. The retained fit is unchanged.
-/

namespace MeanTree.Merge
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {x y i j : I} {t : Kernel I} {b c : ℝ}

structure Shape (t : Kernel I) (b c : ℝ) : Prop where
  sim : Similar t b
  diag : ∀ i, t i i = b
  ultra : Ultra t
  off : ∀ i j, i ≠ j → t i j ≤ c

def raise (b : ℝ) (t : Kernel I) : Kernel I := fun i j => if i = j then b else t i j

private theorem raised (ht : Similar t c) (hu : Ultra t) (hb : 0 ≤ b) (hcb : c ≤ b) :
    Shape (raise b t) b c := by
  have sym (i j : I) : raise b t i j = raise b t j i := by
    simp only [raise, eq_comm (a := i) (b := j), ht.symm i j]
  have hi (i j : I) : raise b t i j ≤ b := by
    unfold raise
    split
    · exact le_rfl
    · exact (ht.le _ _).trans hcb
  refine ⟨⟨sym, ?_, hi⟩, ?_, ?_, ?_⟩
  · intro i j
    unfold raise
    split
    · exact hb
    · exact ht.nn _ _
  · intro i
    simp [raise]
  · intro i j k
    by_cases ij : i = j
    · exact (min_le_left _ _).trans (by simpa [raise, ij] using hi i k)
    by_cases ik : i = k
    · subst k
      exact (min_le_right _ _).trans_eq (sym _ _)
    by_cases jk : j = k
    · subst k
      exact min_le_left _ _
    simpa only [raise, ij, ik, jk, ↓reduceIte] using hu i j k
  · intro i j ne
    simpa [raise, ne] using ht.le i j

/-- The singleton fit can use zero between all distinct indices. -/
theorem flat (hb : 0 ≤ b) (hc : 0 ≤ c) : Shape (raise b (fun _ _ : I => 0)) b c := by
  have h : Shape (raise b (fun _ _ : I => 0)) b 0 :=
    raised ⟨fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
      (fun _ _ _ => min_le_left _ _) hb hb
  exact ⟨h.sim, h.diag, h.ultra, fun _ _ ne => (h.off _ _ ne).trans hc⟩

def parent (x y i : I) := if i = y then x else i

def expand (x y : I) (b c : ℝ) (t : Kernel I) : Kernel I :=
  raise b (fun i j => min c (t (parent x y i) (parent x y j)))

theorem expanded (x y : I) (ht : Shape t b c) (hc : 0 ≤ c) (hcb : c ≤ b) :
    Shape (expand x y b c t) b c := by
  apply raised _ _ (hc.trans hcb) hcb
  · refine ⟨?_, fun _ _ => le_min hc (ht.sim.nn _ _), fun _ _ => min_le_left _ _⟩
    intro i j
    rw [ht.sim.symm]
  · intro i j k
    apply le_min
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans (ht.ultra _ _ _)

theorem expand_fix (ht : Shape t b c) (iy : i ≠ y) (jy : j ≠ y) :
    expand x y b c t i j = t i j := by
  by_cases eq : i = j
  · subst j
    simp [expand, raise, ht.diag]
  simp [expand, raise, parent, eq, iy, jy, min_eq_right (ht.off _ _ eq)]

theorem expand_copy (ht : Shape t b c) (ix : i ≠ x) (iy : i ≠ y) :
    expand x y b c t y i = t x i := by
  simp [expand, raise, parent, iy.symm, iy, min_eq_right (ht.off _ _ ix.symm)]

theorem expand_pair (ht : Shape t b c) (ne : x ≠ y) (hcb : c ≤ b) :
    expand x y b c t y x = c := by
  simp [expand, raise, parent, ne, ne.symm, ht.diag, min_eq_left hcb]

end
end MeanTree.Merge
