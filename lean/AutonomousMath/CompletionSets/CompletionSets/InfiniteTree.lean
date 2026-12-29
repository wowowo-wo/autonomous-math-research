import CompletionSets.Basic

/-! # Sharp boxes from upper metrics and a tree with two centers -/

namespace CompletionSets.Obstruction
noncomputable section
open scoped Classical

variable {X : Type*}

/-- Truncation gives strict metrics with arbitrarily small distances. -/
theorem zero_box {U : Table X} (m : Strict U) : Sharp (fun _ _ => 0) U := by
  refine ⟨⟨m,fun i j => ⟨m.nn i j,le_rfl⟩⟩,?_⟩
  intro x y b low
  by_contra! pos
  let q : Table X := fun i j => min (U i j) (b/2)
  have hb := half_pos pos
  have nn (i j) : 0 ≤ q i j := le_min (m.nn _ _) hb.le
  have mq : Strict q := by
    refine ⟨⟨nn,fun i => ?_,fun i j => ?_,fun i j k => ?_⟩,fun ne => lt_min (m.pos ne) hb⟩
    · simp [q,m.diag,min_eq_left hb.le]
    · unfold q
      rw [m.symm i j]
    by_cases l : U i j ≤ b/2
    · by_cases r : U j k ≤ b/2
      · unfold q
        rw [min_eq_left l,min_eq_left r]
        exact (min_le_left _ _).trans (m.tri _ _ _)
      have eq : q j k = b/2 := min_eq_right (le_of_not_ge r)
      rw [eq]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (nn _ _))
    have eq : q i j = b/2 := min_eq_right (le_of_not_ge l)
    rw [eq]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (nn _ _))
  exact (half_lt_self pos).not_ge ((low q ⟨mq,fun _ _ => ⟨nn _ _,min_le_left _ _⟩⟩).trans
    (min_le_right _ _))

theorem max_strict {d e : Table X} (a : Strict d) (b : Strict e) :
    Strict (fun i j => max (d i j) (e i j)) where
  nn i j := (a.nn i j).trans (le_max_left _ _)
  diag i := by simp [a.diag,b.diag]
  symm i j := by rw [a.symm i j,b.symm i j]
  tri i j k := max_le
    ((a.tri i j k).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((b.tri i j k).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  pos ne := (a.pos ne).trans_le (le_max_left _ _)

/-- A unit edge joins the two groups of leaves. -/
def branch (P : X → Prop) (x y : X) : ℝ := if P x ↔ P y then 0 else 1

theorem branch_nn (P : X → Prop) (x y : X) : 0 ≤ branch P x y := by
  unfold branch
  split
  · exact le_rfl
  exact zero_le_one

theorem branch_tri (P : X → Prop) (x y z : X) :
    branch P x z ≤ branch P x y + branch P y z := by
  by_cases cross : P x ↔ P z
  · rw [show branch P x z = 0 from ite_eq_left cross]
    exact add_nonneg (branch_nn _ _ _) (branch_nn _ _ _)
  rw [show branch P x z = 1 from ite_eq_right cross]
  by_cases l : P x ↔ P y
  · have r : ¬ (P y ↔ P z) := fun p => cross (l.trans p)
    rw [show branch P y z = 1 from ite_eq_right r]
    exact le_add_of_nonneg_left (branch_nn _ _ _)
  rw [show branch P x y = 1 from ite_eq_right l]
  exact le_add_of_nonneg_right (branch_nn _ _ _)

def tree (P : X → Prop) (u : X → ℝ) : Table X :=
  fun x y => if x = y then 0 else u x + u y + branch P x y

theorem tree_pseudo (P : X → Prop) {u : X → ℝ} (nn : ∀ x, 0 ≤ u x) :
    Pseudo (tree P u) := by
  have nonneg (i j) : 0 ≤ tree P u i j := by
    unfold tree
    split
    · exact le_rfl
    exact add_nonneg (add_nonneg (nn i) (nn j)) (branch_nn _ _ _)
  refine ⟨nonneg,fun _ => by simp [tree],?_,?_⟩
  · intro i j
    unfold tree branch
    rw [eq_comm (a := i),add_comm (u i)]
    by_cases h : P i <;> simp [h]
  intro i j k
  by_cases ij : i = j
  · simp [tree,ij]
  by_cases jk : j = k
  · simp [tree,jk]
  by_cases ik : i = k
  · rw [show tree P u i k = 0 from ite_eq_left ik]
    exact add_nonneg (nonneg _ _) (nonneg _ _)
  simp only [tree,ite_eq_right ij,ite_eq_right jk,ite_eq_right ik]
  linarith only [branch_tri P i j k,nn j]

variable {w : Table X} {c : X → ℝ} {P : X → Prop} {x y : X}

/-- The original star takes precisely the weights as its distances. -/
theorem star_metric (nn : ∀ x, 0 ≤ c x) (pos : ∀ x y, x ≠ y → 0 < w x y)
    (eq : ∀ x y, x ≠ y → w x y = c x + c y) :
    ∃ d, Strict d ∧ ∀ x y, x ≠ y → d x y = w x y := by
  let d := tree (fun _ : X => True) c
  have val (i j) (ne : i ≠ j) : d i j = w i j := by
    simp [d,tree,branch,ne,eq i j ne]
  exact ⟨d,⟨tree_pseudo _ nn,fun {i j} ne => (pos i j ne).trans_eq (val i j ne).symm⟩,val⟩

/-- Two distinguished labels have height zero on opposite sides of
the unit edge. All other heights are strictly positive. -/
theorem tree_metric (left : P x) (right : ¬ P y) :
    ∃ U, Strict U ∧
      (∀ i, i ≠ x → i ≠ y → P i → 0 < c i → U x i = c i) ∧
      (∀ i, i ≠ x → i ≠ y → ¬ P i → 0 < c i → U i y = c i) := by
  let u (z) := if z = x ∨ z = y then 0 else if 0 < c z then c z else 1
  have nonneg (z) : 0 ≤ u z := by
    unfold u
    split
    · exact le_rfl
    split
    · exact le_of_lt (by assumption)
    exact zero_le_one
  have tiny {z} (hz : u z ≤ 0) : z = x ∨ z = y := by
    by_contra h
    unfold u at hz
    rw [ite_eq_right h] at hz
    split at hz <;> linarith
  have ux : u x = 0 := by simp [u]
  have uy : u y = 0 := by simp [u]
  refine ⟨tree P u,⟨tree_pseudo P nonneg,?_⟩,?_,?_⟩
  · intro i j ne
    rw [tree,ite_eq_right ne]
    by_cases same : P i ↔ P j
    · rw [show branch P i j = 0 from ite_eq_left same,add_zero]
      by_contra! h
      have hi := tiny (z := i) (by linarith only [h,nonneg j])
      have hj := tiny (z := j) (by linarith only [h,nonneg i])
      grind
    rw [show branch P i j = 1 from ite_eq_right same]
    exact add_pos_of_nonneg_of_pos (add_nonneg (nonneg i) (nonneg j)) zero_lt_one
  · intro i ix iy here hp
    rw [tree,ite_eq_right (Ne.symm ix),ux,zero_add,
      show branch P x i = 0 from ite_eq_left (iff_of_true left here),add_zero]
    simp [u,ix,iy,hp]
  intro i ix iy here hp
  rw [tree,ite_eq_right iy,uy,add_zero,
    show branch P i y = 0 from ite_eq_left (iff_of_false here right),add_zero]
  simp [u,ix,iy,hp]

end
end CompletionSets.Obstruction
