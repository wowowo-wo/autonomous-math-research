import ComponentCosts.Costs
import ComponentCosts.Consequences

/-! Small observed ranges can make all deadlines redundant. -/
namespace ComponentCosts.Observations

open Gadget
open scoped Classical

def Input.resolved (P : Input 1) (q : ℝ) : Prop :=
  letI := P.metric
  ∀ i, ∀ x ∈ P.R i, ∀ y ∈ P.R i, ∃ k, P.R k ⊆ P.R i ∧ x ∈ P.R k ∧ y ∈ P.R k ∧
    ∀ u ∈ P.R k, ∀ v ∈ P.R k, dist u v ≤ q * dist x y

private noncomputable def flat (P : Input 1) : Input 1 :=
  { P with metric :=
    { dist := fun x y => if x = y then 0 else 1
      dist_self := by intro x; simp
      dist_comm := by intro x y; simp [eq_comm]
      dist_triangle := by
        intro x y z
        split_ifs <;> norm_num
        grind
      eq_of_dist_eq_zero := by
        intro x y h
        by_contra ne
        simp [ne] at h } }

private theorem flat_budget {μ : ℝ} (P : Input 1) (hμ : 1 ≤ μ) (h : P.resolved (μ*μ))
    (K : Type) [Field K] (d r : ℕ) :
    P.Budget hμ K d r ↔ (flat P).Budget le_rfl K d r := by
  let := P.metric
  let := Fintype.ofEquiv (Fin P.m) (P.loc.trans (Equiv.prodUnique P.X (Fin 1)))
  rw [P.budget_iff_test, (flat P).budget_iff_test]
  change Test P.R dist (μ*μ) K d r ↔
    Test P.R (fun x y => if x = y then 0 else 1) (1*1) K d r
  constructor
  · rintro ⟨L,fin,j,s,v,cost,_,valid,covered⟩
    refine ⟨L,fin,j,fun _ => 1,v,cost,fun _ => zero_le_one,?_,?_⟩
    · intro l W hw
      apply valid l
      intro x hx y hy _
      exact hw x hx y hy (by by_cases e : x = y <;> simp [e])
    · intro i x hx y hy w W hw
      by_cases ne : x = y
      · simp [delta, ne]
      apply covered i x hx y hy w W
      intro l sub _
      exact hw l sub (by simp [ne])
  · rintro ⟨L,fin,j,s,v,cost,_,valid,covered⟩
    let F (l : L) := Finset.univ.filter fun e : P.X × P.X =>
      e.1 ∈ P.R (j l) ∧ e.2 ∈ P.R (j l)
    let T (l : L) := insert (0 : ℝ) ((F l).image fun e => dist e.1 e.2)
    have ne (l : L) : (T l).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    let t (l : L) := (T l).max' (ne l)
    refine ⟨L,fin,j,t,v,cost,fun l => Finset.le_max' (T l) 0 (Finset.mem_insert_self _ _),
      ?_,?_⟩
    · intro l W hw
      apply valid l
      intro x hx y hy _
      apply hw x hx y hy
      apply Finset.le_max'
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy⟩,rfl⟩)
    · intro i x hx y hy w W hw
      obtain ⟨k,sub,xk,yk,diam⟩ := h i x hx y hy
      apply covered k x xk y yk w W
      intro l hl _
      apply hw l (Set.Subset.trans hl sub)
      apply Finset.max'_le
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact mul_nonneg (mul_self_nonneg μ) dist_nonneg
      obtain ⟨⟨u,z⟩,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_,hu,hz⟩ := Finset.mem_filter.mp hu
      exact diam u (hl hu) z (hl hz)

theorem resolved_uniform (P : Input 1) :
    ∃ n : ℕ, ∀ (μ : ℝ) (hμ : 1 ≤ μ), P.resolved (μ*μ) →
      ∀ (K : Type) [Field K] (d r : ℕ), P.Budget hμ K d r ↔ n*d ≤ r := by
  have within : (flat P).onScales {1,1} := by
    intro x y ne
    change (if x = y then 0 else 1 : ℝ) ∈ ({1,1} : Set ℝ)
    simp [ne]
  obtain ⟨n, law⟩ := two_distances (μ := 1) le_rfl (flat P) within
  exact ⟨n, fun _ hμ h K _ d r => (flat_budget P hμ h K d r).trans (law K d r)⟩

theorem resolved_cost {μ : ℝ} (P : Input 1) (hμ : 1 ≤ μ) (h : P.resolved (μ*μ)) :
    P.linearCost hμ := by
  obtain ⟨n, law⟩ := resolved_uniform P
  exact ⟨n, law μ hμ h⟩

end ComponentCosts.Observations
