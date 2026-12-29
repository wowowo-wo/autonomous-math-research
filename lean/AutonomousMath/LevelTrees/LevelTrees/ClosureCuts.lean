import LevelTrees.Closure

/-! # Strict cuts survive passage to the metric closure

A potential constant on each side certifies the tree edge length.
For any other pair crossing the same cut, a small outward movement
of one endpoint gives a strictly better certificate.
-/
namespace LevelTrees.Net

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} (N : Net V E)

private def bank (e : E) (x u : V) := if N.c e u = N.c e x then N.w e else 0

private theorem bank_le (e : E) (x u v : V) :
    |N.bank e x u - N.bank e x v| ≤ N.w e := by
  have h := N.pos e
  unfold bank
  split <;> split <;> rw [abs_sub_le_iff] <;> constructor <;> linarith

private theorem bank_other (e : E) (x : V) {j : E} (h : j ≠ e) :
    N.bank e x (N.l j) = N.bank e x (N.r j) := by
  unfold bank
  rw [N.basis_eq (Ne.symm h)]

private theorem bank_extra (e : E) (x : V) {u v : V} {a : ℝ} (h : N.extra u v a) :
    |N.bank e x u - N.bank e x v| + 1 ≤ a := by
  by_cases p : N.c e u = N.c e v
  · simpa [bank, p] using N.extra_pos h
  exact (add_le_add_left (N.bank_le e x u v) _).trans (N.strict h e p)

private theorem bank_lip (e : E) (x : V) : N.Lip (N.bank e x) := by
  constructor
  · intro j
    by_cases h : j = e
    · subst j
      exact N.bank_le _ _ _ _
    rw [N.bank_other e x h, sub_self, abs_zero]
    exact (N.pos j).le
  intro u v a h
  linarith only [N.bank_extra e x h]

private def bump (δ : ℝ) (x u : V) := if u = x then δ else 0

private theorem bump_le {δ : ℝ} (pos : 0 < δ) (x u v : V) :
    |bump δ x u - bump δ x v| ≤ δ := by
  unfold bump
  split <;> split <;> rw [abs_sub_le_iff] <;> constructor <;> linarith

variable [Fintype E]

private theorem clearance :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ j, δ ≤ N.w j := by
  let S := insert (1:ℝ) (univ.image N.w)
  have ne : S.Nonempty := ⟨1,mem_insert_self _ _⟩
  refine ⟨S.min' ne, ?_, S.min'_le _ (mem_insert_self _ _), fun j =>
    S.min'_le _ (mem_insert_of_mem (mem_image_of_mem N.w (mem_univ j)))⟩
  rcases mem_insert.mp (S.min'_mem ne) with eq|h
  · exact eq.symm ▸ one_pos
  obtain ⟨j,_,eq⟩ := mem_image.mp h
  exact eq ▸ N.pos j

theorem cheap_pos {x y : V} (h : x ≠ y) : 0 < N.cheap x y := by
  obtain ⟨δ,pos,top,low⟩ := N.clearance
  have lip : N.Lip (bump δ x) := by
    refine ⟨fun j => (bump_le pos _ _ _).trans (low j), ?_⟩
    exact fun {_ _ _} a => (bump_le pos _ _ _).trans (top.trans (N.extra_pos a))
  have b := N.le_cheap lip x y
  simp only [bump, ite_true, ite_eq_right (Ne.symm h), sub_zero, abs_of_pos pos] at b
  exact pos.trans_le b

theorem cheap_metric : IsMetric N.cheap :=
  ⟨N.cheap_symm,N.cheap_diag,N.cheap_nn,fun h => N.cheap_pos h,N.cheap_tri⟩

theorem full_pos {x y : V} (h : x ≠ y) : 0 < N.full x y :=
  (N.cheap_pos h).trans_le (N.cheap_le_full x y)

theorem full_metric : IsMetric N.full :=
  ⟨N.full_symm,N.full_diag,N.full_nn,fun h => N.full_pos h,N.full_tri⟩

theorem cheap_cut (e : E) {x y : V} (h : N.c e x ≠ N.c e y) : N.w e ≤ N.cheap x y := by
  have b := N.le_cheap (N.bank_lip e x) x y
  simpa only [bank, ite_true, ite_eq_right (Ne.symm h), sub_zero, abs_of_pos (N.pos e)] using b

theorem cheap_edge (e : E) : N.cheap (N.l e) (N.r e) = N.w e :=
  le_antisymm ((N.cheap_le_full _ _).trans_eq (N.full_edge e)) (N.cheap_cut e (N.basis_ne e))

private theorem outward (e : E) {x y : V} (h : N.c e x ≠ N.c e y)
    (xl : x ≠ N.l e) (xr : x ≠ N.r e) : N.w e < N.cheap x y := by
  obtain ⟨δ,pos,top,low⟩ := N.clearance
  let f := fun u => N.bank e x u + bump δ x u
  have bound (u v) : |f u - f v| ≤ |N.bank e x u - N.bank e x v| + δ := by
    rw [show f u - f v = N.bank e x u - N.bank e x v + (bump δ x u - bump δ x v)
      by unfold f; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (bump_le pos _ _ _))
  have good : N.Lip f := by
    constructor
    · intro j
      by_cases p : j = e
      · subst j
        simpa only [f, bump, ite_eq_right (Ne.symm xl), ite_eq_right (Ne.symm xr), add_zero]
          using N.bank_le e x (N.l e) (N.r e)
      apply (bound _ _).trans
      rw [N.bank_other e x p, sub_self, abs_zero, zero_add]
      exact low j
    intro u v a h'
    exact (bound _ _).trans ((add_le_add le_rfl top).trans (N.bank_extra e x h'))
  have xy : x ≠ y := fun k => h (congrArg (N.c e) k)
  have b := N.le_cheap good x y
  simp only [f, bank, bump, ite_true, ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm xy),
    add_zero, sub_zero, abs_of_pos (add_pos (N.pos e) pos)] at b
  exact (lt_add_of_pos_right _ pos).trans_le b

theorem cheap_strict (e : E) {x y : V} (h : N.c e x ≠ N.c e y)
    (a : ¬(x = N.l e ∧ y = N.r e)) (b : ¬(x = N.r e ∧ y = N.l e)) :
    N.w e < N.cheap x y := by
  by_cases xl : x = N.l e
  · rw [N.cheap_symm]
    exact N.outward e (Ne.symm h) (fun p => h (by rw [p,xl])) (fun p => a ⟨xl,p⟩)
  by_cases xr : x = N.r e
  · rw [N.cheap_symm]
    exact N.outward e (Ne.symm h) (fun p => b ⟨xr,p⟩) (fun p => h (by rw [p,xr]))
  exact N.outward e h xl xr

theorem full_strict (e : E) {x y : V} (h : N.c e x ≠ N.c e y)
    (a : ¬(x = N.l e ∧ y = N.r e)) (b : ¬(x = N.r e ∧ y = N.l e)) :
    N.w e < N.full x y :=
  (N.cheap_strict e h a b).trans_le (N.cheap_le_full _ _)

end
end LevelTrees.Net
