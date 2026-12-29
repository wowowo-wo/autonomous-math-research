import LevelTrees.Net

/-! # Metric closures of a tree and its augmented network

The fundamental cuts expand any potential difference as a sum of
edge differences. This controls the supremum defining the augmented
distance without having to choose a shortest path.
-/

namespace LevelTrees

open Finset
open scoped Classical
noncomputable section

variable {V E : Type}

structure IsMetric (d : V → V → ℝ) : Prop where
  symm : ∀ x y, d x y = d y x
  diag : ∀ x, d x x = 0
  nn : ∀ x y, 0 ≤ d x y
  pos : ∀ {x y}, x ≠ y → 0 < d x y
  tri : ∀ x y z, d x y ≤ d x z + d z y

theorem IsMetric.lip {d : V → V → ℝ} (hd : IsMetric d) (x y z : V) :
    |d x y - d x z| ≤ d y z := by
  rw [abs_sub_le_iff]
  have h := hd.tri x y z
  rw [hd.symm z y] at h
  constructor <;> linarith only [h,hd.tri x z y]

namespace Net

variable (N : Net V E)

theorem basis_ne (e : E) : N.c e (N.l e) ≠ N.c e (N.r e) :=
  (N.basis e e).mpr rfl

theorem basis_eq {e j : E} (h : e ≠ j) : N.c e (N.l j) = N.c e (N.r j) :=
  by_contra fun p => h ((N.basis e j).mp p)

theorem ends_ne (e : E) : N.l e ≠ N.r e := fun h => N.basis_ne e (congrArg (N.c e) h)

/-- Boolean connectivity propagates any constant-on-edges function. -/
theorem span_value {A : Type} (f : V → A) (h : ∀ e, f (N.l e) = f (N.r e)) (x y : V) :
    f x = f y := by
  have e := N.span (fun v => decide (f x = f v)) (fun i => by rw [h i]) x y
  simpa using e

theorem zero_lip : N.Lip (fun _ => 0) := by
  constructor
  · intro e
    simpa using (N.pos e).le
  intro x y a h
  simpa using zero_le_one.trans (N.extra_pos h)

theorem cheap_le {x y : V} {a : ℝ} (h : ∀ f, N.Lip f → |f x - f y| ≤ a) :
    N.cheap x y ≤ a := by
  apply csSup_le
  · exact ⟨_,_,N.zero_lip,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

theorem cheap_extra {x y : V} {a : ℝ} (h : N.extra x y a) : N.cheap x y ≤ a :=
  N.cheap_le fun _ hf => hf.2 h

variable [Fintype E]

private def side (f : V → ℝ) (e : E) (x : V) : ℝ :=
  if N.c e x = N.c e (N.l e) then f (N.l e) else f (N.r e)

private theorem expansion (f : V → ℝ) (x y : V) :
    f x - f y = ∑ e, (N.side f e x - N.side f e y) := by
  let g := fun v => f v - ∑ e, N.side f e v
  have edge (i : E) : g (N.l i) = g (N.r i) := by
    have diff : (∑ e, N.side f e (N.l i)) - ∑ e, N.side f e (N.r i) = f (N.l i) - f (N.r i) := by
      rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
      · simp only [side, ite_true, ite_eq_right (Ne.symm (N.basis_ne i))]
      intro e _ h
      simp only [side, N.basis_eq h, sub_self]
    unfold g
    linarith only [diff]
  have eq := N.span_value g edge x y
  rw [sum_sub_distrib]
  unfold g at eq
  linarith only [eq]

theorem le_full {f : V → ℝ} (h : ∀ e, |f (N.l e) - f (N.r e)| ≤ N.w e) (x y : V) :
    |f x - f y| ≤ N.full x y := by
  rw [N.expansion]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  by_cases p : N.c e x = N.c e y
  · simp [side, p]
  rw [ite_eq_right p]
  unfold side
  split <;> split
  · simpa using (N.pos e).le
  · exact h e
  · rw [abs_sub_comm]
    exact h e
  · simpa using (N.pos e).le

theorem full_edge (e : E) : N.full (N.l e) (N.r e) = N.w e := by
  rw [full, sum_eq_single_of_mem e (mem_univ _)]
  · exact ite_eq_right (N.basis_ne e)
  intro j _ h
  exact ite_eq_left (N.basis_eq h)

theorem full_nn (x y : V) : 0 ≤ N.full x y :=
  sum_nonneg fun e _ => by split <;> first | exact le_rfl | exact (N.pos e).le

theorem full_symm (x y : V) : N.full x y = N.full y x := by
  refine sum_congr rfl fun e _ => ?_
  simp only [eq_comm (a := N.c e x) (b := N.c e y)]

theorem full_diag (x : V) : N.full x x = 0 := by simp [full]

theorem full_tri (x y z : V) : N.full x y ≤ N.full x z + N.full z y := by
  unfold full
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have h := N.pos e
  by_cases p : N.c e x = N.c e z
  · simp [p]
  rw [ite_eq_right p]
  split <;> split <;> linarith

theorem full_lip (x : V) : ∀ e, |N.full x (N.l e) - N.full x (N.r e)| ≤ N.w e := by
  intro e
  have left := N.full_tri x (N.l e) (N.r e)
  have right := N.full_tri x (N.r e) (N.l e)
  rw [N.full_symm (N.r e), N.full_edge] at left
  rw [N.full_edge] at right
  rw [abs_sub_le_iff]
  constructor <;> linarith only [left,right]

theorem le_cheap {f : V → ℝ} (h : N.Lip f) (x y : V) :
    |f x - f y| ≤ N.cheap x y := by
  refine le_csSup ⟨N.full x y, ?_⟩ ⟨f,h,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  exact N.le_full hg.1 x y

theorem cheap_le_full (x y : V) : N.cheap x y ≤ N.full x y :=
  N.cheap_le fun _ h => N.le_full h.1 x y

theorem cheap_nn (x y : V) : 0 ≤ N.cheap x y :=
  (abs_nonneg _).trans (N.le_cheap N.zero_lip x y)

theorem cheap_symm (x y : V) : N.cheap x y = N.cheap y x := by
  have h (u v : V) : N.cheap u v ≤ N.cheap v u := by
    apply N.cheap_le
    intro f hf
    rw [abs_sub_comm]
    exact N.le_cheap hf _ _
  exact le_antisymm (h _ _) (h _ _)

theorem cheap_diag (x : V) : N.cheap x x = 0 :=
  le_antisymm ((N.cheap_le_full x x).trans_eq (N.full_diag x)) (N.cheap_nn _ _)

theorem cheap_tri (x y z : V) : N.cheap x y ≤ N.cheap x z + N.cheap z y := by
  refine N.cheap_le fun f hf => (abs_sub_le _ (f z) _).trans ?_
  exact add_le_add (N.le_cheap hf x z) (N.le_cheap hf z y)

theorem cheap_lip (x : V) : N.Lip (N.cheap x) := by
  have h (y z) : |N.cheap x y - N.cheap x z| ≤ N.cheap y z := by
    have a := N.cheap_tri x y z
    rw [N.cheap_symm z y] at a
    rw [abs_sub_le_iff]
    constructor <;> linarith only [a,N.cheap_tri x z y]
  exact ⟨fun e => (h _ _).trans ((N.cheap_le_full _ _).trans_eq (N.full_edge e)),
    fun {_ _ _} a => (h _ _).trans (N.cheap_extra a)⟩

end Net
end
end LevelTrees
