import CompletionSets.Basic

/-! # Exact envelopes for a matching with positive lower floor -/

namespace CompletionSets.Necessity
noncomputable section
open scoped Classical

variable {X : Type*}

/-- Isolated points are allowed. Diagonal pairs are immaterial. -/
structure Matching (P : X → X → Prop) : Prop where
  symm : ∀ {x y}, P x y → P y x
  unique : ∀ {x y z}, P x y → P x z → y = z

/-- The distance of a matched pair is prescribed by either endpoint.
All other distinct pairs receive the common value k. -/
def box (P : X → X → Prop) (r : X → ℝ) (k : ℝ) : Table X :=
  fun x y => if x = y then 0 else if P x y then r x else k

/-- Floor and ceiling bound every prescribed distance. -/
structure Values (P : X → X → Prop) (r : X → ℝ) (B : ℝ) : Prop where
  unit : 1 ≤ B
  lo : ∀ x, 1 ≤ r x
  hi : ∀ x, r x ≤ B
  eq : ∀ {x y}, P x y → r x = r y

variable {P : X → X → Prop} {r r' : X → ℝ} {B : ℝ} {x y : X}

@[simp] theorem box_diag (P : X → X → Prop) (r : X → ℝ) (k : ℝ) (x : X) :
    box P r k x x = 0 := by simp [box]

theorem box_eq (k : ℝ) (ne : x ≠ y) (m : P x y) : box P r k x y = r x := by
  simp [box,ne,m]

theorem box_free (k : ℝ) (ne : x ≠ y) (m : ¬ P x y) : box P r k x y = k := by
  simp [box,ne,m]

theorem box_symm (matchP : Matching P) (h : Values P r B) (k : ℝ) (x y : X) :
    box P r k x y = box P r k y x := by
  by_cases ne : x = y
  · rw [ne]
  by_cases m : P x y
  · rw [box_eq k ne m,box_eq k (Ne.symm ne) (matchP.symm m),h.eq m]
  rw [box_free k ne m,box_free k (Ne.symm ne) (mt matchP.symm m)]

theorem box_pos (h : Values P r B) (ne : x ≠ y) : 0 < box P r B x y := by
  unfold box
  rw [ite_eq_right ne]
  split
  · exact zero_lt_one.trans_le (h.lo _)
  exact zero_lt_one.trans_le h.unit

theorem box_nn (h : Values P r B) (x y : X) : 0 ≤ box P r B x y := by
  by_cases ne : x = y
  · rw [ne,box_diag]
  exact (box_pos h ne).le

theorem box_strict (matchP : Matching P) (h : Values P r B) : Strict (box P r B) where
  nn := box_nn h
  diag := box_diag _ _ _
  symm := box_symm matchP h B
  pos := fun ne => box_pos h ne
  tri x y z := by
    by_cases xy : x = y
    · rw [xy,box_diag,zero_add]
    by_cases yz : y = z
    · rw [yz,box_diag,add_zero]
    by_cases xz : x = z
    · rw [xz,box_diag]
      exact add_nonneg (box_nn h _ _) (box_nn h _ _)
    have ceiling : box P r B x z ≤ B := by
      unfold box
      rw [ite_eq_right xz]
      split
      · exact h.hi _
      exact le_rfl
    by_cases m : P x y
    · have free : ¬ P y z := fun e => xz (matchP.unique (matchP.symm m) e)
      rw [box_free B yz free]
      exact ceiling.trans (le_add_of_nonneg_left (box_nn h _ _))
    rw [box_free B xy m]
    exact ceiling.trans (le_add_of_nonneg_right (box_nn h _ _))

theorem fits_box {d : Table X} (metric : Strict d) (floor : ∀ x y, x ≠ y → 1 ≤ d x y)
    (ceiling : ∀ x y, d x y ≤ B) (exactPair : ∀ x y, x ≠ y → P x y → d x y = r x) :
    Fits (box P r 1) (box P r B) d := by
  refine ⟨metric,fun x y => ?_⟩
  by_cases ne : x = y
  · simp [ne,metric.diag]
  by_cases m : P x y
  · simp [box,ne,m,exactPair x y ne m]
  rw [box_free 1 ne m,box_free B ne m]
  exact ⟨floor x y ne,ceiling x y⟩

theorem box_top (matchP : Matching P) (h : Values P r B) :
    Fits (box P r 1) (box P r B) (box P r B) := by
  refine ⟨box_strict matchP h,fun x y => ⟨?_,le_rfl⟩⟩
  by_cases ne : x = y
  · simp [ne]
  by_cases m : P x y
  · simp [box,ne,m]
  rw [box_free 1 ne m,box_free B ne m]
  exact h.unit

def byHeight (u : X → ℝ) : Table X :=
  fun x y => if x = y then 0 else max (u x) (u y)

private theorem height_strict {u : X → ℝ} (hu : ∀ x, 1 ≤ u x) :
    Strict (byHeight u) := by
  have pos {x y} (ne : x ≠ y) : 0 < byHeight u x y := by
    rw [byHeight,ite_eq_right ne]
    exact zero_lt_one.trans_le ((hu _).trans (le_max_left _ _))
  have nn (x y) : 0 ≤ byHeight u x y := by
    by_cases h : x = y
    · simp [byHeight,h]
    exact (pos h).le
  refine ⟨⟨nn,fun _ => by simp [byHeight],?_,?_⟩,fun ne => pos ne⟩
  · intro x y
    unfold byHeight
    rw [eq_comm (a := x),max_comm]
  intro x y z
  by_cases xy : x = y
  · simp [byHeight,xy]
  by_cases yz : y = z
  · simp [byHeight,yz]
  by_cases xz : x = z
  · rw [xz,show byHeight u z z = 0 by simp [byHeight]]
    exact add_nonneg (nn _ _) (nn _ _)
  rw [byHeight,ite_eq_right xz]
  apply max_le
  · exact (show u x ≤ byHeight u x y by
      rw [byHeight,ite_eq_right xy]; exact le_max_left _ _).trans
      (le_add_of_nonneg_right (nn _ _))
  exact (show u z ≤ byHeight u y z by
    rw [byHeight,ite_eq_right yz]; exact le_max_right _ _).trans
    (le_add_of_nonneg_left (nn _ _))

/-- Lowering the heights of x and y to one leaves at least one endpoint
of every prescribed pair at its original height. -/
theorem floor_witness (matchP : Matching P) (h : Values P r B)
    (ne : x ≠ y) (free : ¬ P x y) :
    ∃ d, Fits (box P r 1) (box P r B) d ∧ d x y = 1 := by
  let u (z : X) := if z = x ∨ z = y then (1:ℝ) else r z
  have hu (z) : 1 ≤ u z ∧ u z ≤ r z := by
    unfold u
    split
    · exact ⟨le_rfl,h.lo _⟩
    exact ⟨h.lo _,le_rfl⟩
  refine ⟨byHeight u,fits_box (height_strict fun z => (hu z).1) ?_ ?_ ?_,?_⟩
  · intro a b ab
    rw [byHeight,ite_eq_right ab]
    exact (hu a).1.trans (le_max_left _ _)
  · intro a b
    unfold byHeight
    split
    · exact zero_le_one.trans h.unit
    exact max_le ((hu _).2.trans (h.hi _)) ((hu _).2.trans (h.hi _))
  · intro a b ab m
    rw [byHeight,ite_eq_right ab]
    apply le_antisymm (max_le (hu a).2 ((hu b).2.trans_eq (h.eq m).symm))
    by_cases ha : a = x ∨ a = y
    · have hb : ¬ (b = x ∨ b = y) := by
        intro hb
        rcases ha with rfl|rfl <;> rcases hb with hb|hb
        · exact ab hb.symm
        · exact free (hb ▸ m)
        · exact free (matchP.symm (hb ▸ m))
        exact ab hb.symm
      rw [h.eq m,show u b = r b from ite_eq_right hb]
      exact le_max_right _ _
    rw [show u a = r a from ite_eq_right ha]
    exact le_max_left _ _
  simp [byHeight,ne,u]

theorem box_sharp (matchP : Matching P) (h : Values P r B) :
    Sharp (box P r 1) (box P r B) := by
  have top := box_top matchP h
  refine ⟨top,fun x y b lower => ?_⟩
  by_cases ne : x = y
  · simpa [ne] using lower _ top
  by_cases m : P x y
  · simpa [box,ne,m] using lower _ top
  obtain ⟨_,fit,eq⟩ := floor_witness matchP h ne m
  rw [box_free 1 ne m]
  exact (lower _ fit).trans_eq eq

theorem box_within {w : Table X} (nn : ∀ i j, 0 ≤ w i j)
    (close : ∀ i j, i ≠ j → P i j → r i ≤ r' i + w i j ∧ r' i ≤ r i + w i j)
    (k : ℝ) : Within w (box P r k) (box P r' k) := by
  intro i j
  by_cases ne : i = j
  · simpa [ne] using nn j j
  by_cases m : P i j
  · rw [box_eq k ne m,box_eq k ne m]
    exact close i j ne m
  rw [box_free k ne m,box_free k ne m]
  exact ⟨le_add_of_nonneg_right (nn i j),le_add_of_nonneg_right (nn i j)⟩

end
end CompletionSets.Necessity
