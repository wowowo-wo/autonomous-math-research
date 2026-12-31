import OrbitRadius.GroupDecorationFinite
import OrbitRadius.Nerve

namespace OrbitRadius.GroupExamples

structure Relation (G : Type) [Group G] where
  edge : G → G → Prop
  refl : ∀ x, edge x x
  sym : ∀ x y, edge x y ↔ edge y x
  inv : ∀ a x y, edge (a*x) (a*y) ↔ edge x y
  invRight : ∀ a x y, edge (x*a) (y*a) ↔ edge x y

namespace Relation
variable {G : Type} [Group G] (E : Relation G)
open Classical

noncomputable def cost (x y : G) : ℝ :=
  if x = y then 0 else if E.edge x y then 1 else 2

theorem limits {x y : G} (h : x ≠ y) : 1 ≤ E.cost x y ∧ E.cost x y ≤ 2 := by
  unfold cost
  rw [ite_eq_right h]
  split <;> norm_num

noncomputable def metric : Mat G where
  d := E.cost
  refl x := by simp [cost]
  symm x y := by unfold cost; rw [E.sym x y,eq_comm (a := x)]
  pos := by intro x y h; linarith [(E.limits h).1]
  tri x y z := by
    by_cases e : x = y
    · subst y; simp [cost]
    by_cases w : y = z
    · subst z; simp [cost]
    by_cases k : x = z
    · rw [k,show E.cost z z = 0 by simp [cost]]
      rw [k] at e
      linarith [(E.limits e).1,(E.limits w).1]
    linarith [(E.limits e).1,(E.limits w).1,(E.limits k).2]

theorem test (x y : G) : E.metric.d x y ≤ 1 ↔ E.edge x y := by
  change E.cost x y ≤ 1 ↔ _
  unfold cost
  by_cases h : x = y
  · subst y; simp [E.refl]
  rw [ite_eq_right h]
  split <;> simp_all

theorem decorated [Finite G] :
    ∃ s : GroupDecoration.Spec E.metric, s.ε = 1/2 ∧ s.C = 4 := by
  have inv (a x y : G) : E.metric.d (a*x) (a*y) = E.metric.d x y := by
    simp only [metric,cost,mul_right_inj,E.inv]
  have invR (a x y : G) : E.metric.d (x*a) (y*a) = E.metric.d x y := by
    simp only [metric,cost,mul_left_inj,E.invRight]
  have low (x y : G) (h : x ≠ y) : 1/2 < E.metric.d x y :=
    lt_of_lt_of_le (by norm_num) (E.limits h).1
  have high (x y : G) : E.metric.d x y < 4 := by
    by_cases h : x = y
    · rw [h,E.metric.refl]; norm_num
    exact lt_of_le_of_lt (E.limits h).2 (by norm_num)
  let _ : Fintype G := Fintype.ofFinite G
  let e := Fintype.equivFin G
  let N : ℝ := Fintype.card G
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have den : 0 < 4*(N+1) := by linarith
  let tag (x : G) : ℝ := (e x).val / (4*(N+1))
  refine ⟨⟨inv,invR,1/2,4,by norm_num,by norm_num,low,high,tag,?_,?_⟩,rfl,rfl⟩
  · intro x y h
    unfold tag at h
    apply e.injective
    apply Fin.ext
    exact Nat.cast_injective ((div_left_inj₀ den.ne').mp h)
  intro x
  have hx : ((e x).val : ℝ) < N := Nat.cast_lt.mpr (e x).isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) den.le,(div_le_iff₀ den).mpr (by linarith)⟩

end Relation
end OrbitRadius.GroupExamples
