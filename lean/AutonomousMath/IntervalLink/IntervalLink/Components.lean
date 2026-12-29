import IntervalLink.Budgets
import IntervalLink.Obstruction

/-! # Zero-dimensional persistence on intervals, with arbitrary block width -/
namespace IntervalLink.Linear
open Module
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V]

structure Segment (V : Type) [LinearOrder V] where
  lo : V
  hi : V
  ordered : lo ≤ hi

def seg (u v : V) : Segment V := ⟨min u v, max u v, min_le_max⟩
def points (I : Segment V) : Set V := Set.Icc I.lo I.hi

theorem seg_le {x y : V} {I : Segment V} :
    points (seg x y) ⊆ points I ↔ x ∈ points I ∧ y ∈ points I := by
  constructor
  · intro h
    exact ⟨h ⟨min_le_left _ _,le_max_left _ _⟩, h ⟨min_le_right _ _,le_max_right _ _⟩⟩
  · rintro ⟨a,b⟩
    exact Set.Icc_subset_Icc (le_min a.1 b.1) (max_le a.2 b.2)

theorem points_eq {x y : V} (h : x ≤ y) : points (seg x y) = Set.Icc x y := by
  simp [points,seg,h]

variable [Fintype V] (D : V → V → ℝ) (K : Type) [Field K] (b : ℕ)
abbrev VectorAt (V K : Type) (b : ℕ) := (V × Fin b) → K

def row (x y : V) (i : Fin b) : VectorAt V K b :=
  Pi.basisFun K _ (x,i) - Pi.basisFun K _ (y,i)

def system : Levels (Segment V) K (VectorAt V K b) where
  act I t := generated points K (fun p : V × Fin b => seg p.1 p.1)
    (fun _ => 0) (Pi.basisFun K _) I t
  rel I t := generated points K (fun p : (V × V) × Fin b => seg p.1.1 p.1.2)
    (fun p => D p.1.1 p.1.2) (fun p => row K b p.1.1 p.1.2 p.2) I t

def frame : Frame points (system D K b) (V × Fin b) :=
  ⟨Pi.basisFun K _,fun p => seg p.1 p.1,fun _ => 0,fun _ => le_rfl,fun _ _ _ => rfl⟩

variable {D}
theorem active (_hd : Metric D) (I : Segment V) (t : ℝ) (ht : 0 ≤ t) :
    (system D K b).rel I t ≤ (system D K b).act I t := by
  apply generated_le
  rintro ⟨⟨x,y⟩,i⟩ ⟨h,h'⟩
  obtain ⟨hx,hy⟩ := seg_le.mp (show points (seg x y) ⊆ points I from h)
  have a (v : V) (hv : v ∈ points I) : Pi.basisFun K (V × Fin b) (v,i) ∈ (system D K b).act I t :=
    generator_mem points K (fun p : V × Fin b => seg p.1 p.1) (fun _ => 0)
      (Pi.basisFun K _) (v,i) I t ⟨seg_le.mpr ⟨hv,hv⟩,ht⟩
  exact Submodule.sub_mem _ (a x hx) (a y hy)

theorem trivial_at_zero (hd : Metric D) (I : Segment V) : (system D K b).rel I 0 = ⊥ := by
  apply le_bot_iff.mp
  apply generated_le
  rintro ⟨⟨x,y⟩,i⟩ ⟨_,h⟩
  have e : x = y := Classical.byContradiction fun ne => (hd.pos x y ne).not_ge h
  exact (Submodule.mem_bot _).mpr (by simp [row,e])

variable {c : ℝ} {r : ℕ}

theorem cost_iff (hd : Metric D) (hc : 1 ≤ c) :
    QuotientBudget points (system D K b) hc r ↔ Sandwich points (system D K b) (c*c) r := by
  have a : Filtration points (system D K b) :=
    ⟨frame_mono _ (frame D K b),fun _ _ _ _ _ hi ht => generated_mono _ _ _ _ hi ht⟩
  rw [quotient_budget_iff _ _ a]
  exact presentation_iff (frame D K b) (fun _ => rfl) (trivial_at_zero K b hd)
    (active K b hd) a.relations (lt_of_lt_of_le zero_lt_one hc)

end
end IntervalLink.Linear
