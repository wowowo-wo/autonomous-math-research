import ComponentCosts.LocalGrades
import ComponentCosts.Resolution
import ComponentCosts.Classification

/-! A scale obstruction must fit inside the local resolution bound. -/
namespace ComponentCosts.Observations
open Module Slots
open scoped Classical

variable {μ ρ q a b c : ℝ} {S : Set ℝ}

def LocalObstruction (S : Set ℝ) (q ρ : ℝ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Triple q a b c ∧ c ≤ ρ*a

/-- On three sufficiently close scales each nontrivial pair may use
its whole observation range. A diagonal pair uses its singleton. -/
theorem bounded_resolved (P : Input 1) (hρ : 1 ≤ ρ) (t : Triple q a b c)
    (bound : c ≤ ρ*a) (within : P.onScales {a,b,c}) : P.resolved ρ := by
  let := P.metric
  intro i x hx y hy
  by_cases eq : x = y
  · subst y
    refine ⟨P.point x, ?_⟩
    rw [P.singleton]
    refine ⟨Set.singleton_subset_iff.mpr hx, rfl, rfl, ?_⟩
    rintro u (rfl : u = x) v (rfl : v = u)
    simp
  refine ⟨i, Set.Subset.rfl, hx, hy, ?_⟩
  intro u _ v _
  have low : a ≤ dist x y := by
    have h := within x y eq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with e|e|e <;> rw [e]
    · exact t.ab.le
    · exact (t.ab.trans t.bc).le
  have high : dist u v ≤ c := by
    by_cases h : u = v
    · rw [h, dist_self]
      exact ((t.pos.trans t.ab).trans t.bc).le
    have m := within u v h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m
    rcases m with e|e|e <;> rw [e]
    · exact (t.ab.trans t.bc).le
    · exact t.bc.le
  exact high.trans (bound.trans (mul_le_mul_of_nonneg_left low (zero_le_one.trans hρ)))

theorem resolved_localCondition (P : Input 1) (hq : 1 ≤ q)
    (no : ¬ LocalObstruction S q ρ) (within : P.onScales S) (res : P.resolved ρ) :
    P.localCondition q := by
  let := P.metric
  intro i x hx y hy
  obtain ⟨j,sub,xj,yj,small⟩ := res i x hx y hy
  refine ⟨j,sub,xj,yj,?_⟩
  intro u _ v _ w hw z hz ab bc
  by_contra! ac
  have lt : dist x y < dist u v := by
    by_contra! h
    exact ac.not_ge (bc.trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans hq)))
  have pos : 0 < dist x y := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with e | h
    · rw [← e, mul_zero] at ab
      exact (lt.not_ge (ab.trans dist_nonneg)).elim
    · exact h
  have gt := ab.trans_lt ac
  have strict : 1 < q := by
    by_contra! h
    exact lt.not_ge (ab.trans (mul_le_of_le_one_left pos.le h))
  exact no ⟨_, within x y (dist_pos.mp pos),
    _, within u v (dist_pos.mp (pos.trans lt)),
    _, within w z (dist_pos.mp ((pos.trans lt).trans gt)),
    ⟨pos,lt,gt,strict,ab,bc,ac⟩, small w hw z hz⟩

theorem local_dichotomy (S : Set ℝ) (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ) :
    (¬ LocalObstruction S (μ*μ) ρ) ↔
      ∀ P : Input 1, P.onScales S → P.resolved ρ → P.linearCost hμ := by
  constructor
  · intro no P within res
    exact local_rigidity P hμ (resolved_localCondition P
      (one_le_mul_of_one_le_of_one_le hμ hμ) no within res)
  · intro all bad
    obtain ⟨a,ha,b,hb,c,hc,t,bound⟩ := bad
    have obs : Obstruction {a,b,c} (μ*μ) := ⟨a,by simp,b,by simp,c,by simp,t⟩
    obtain ⟨P,n,hP,_,_,_,law⟩ := realize_attainment hμ obs ⊥
    have sub : ({a,b,c} : Set ℝ) ⊆ S :=
      Set.insert_subset_iff.mpr ⟨ha,Set.insert_subset_iff.mpr ⟨hb,Set.singleton_subset_iff.mpr hc⟩⟩
    obtain ⟨m,hm⟩ := all P (fun x y ne => sub (hP x y ne))
      (bounded_resolved P hρ t bound hP)
    have eq (d : ℕ) (hd : 0 < d) : m*d = n*d + 1 := by
      have h (r : ℕ) := (P.cost_le hμ ℚ d r).trans (hm ℚ d r)
      have val := (law ℚ).2.2 d hd
      have hnot : d ∉ (⊥ : AddSubmonoid ℕ) := hd.ne'
      rw [ite_eq_right hnot] at val
      exact (le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)).trans val
    have one := eq 1 (by decide)
    have two := eq 2 (by decide)
    omega

/-- When a triple fits the resolution bound, any matrix predicate can
be realized with a one-relation gap on a resolved ultrametric input. -/
theorem local_matrix_cost (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ)
    (bad : LocalObstruction S (μ*μ) ρ)
    {α β : Type} [Finite α] [Finite β] (L R : β → Expr α) :
    ∃ (P : Input 1) (n : ℕ), P.onScales S ∧ P.resolved ρ ∧ P.strongTriangle ∧
      P.closedRanges ∧ 0 < n ∧
      ∀ (K : Type) [Field K] (d : ℕ), 0 < d →
        P.cost hμ K d = n*d + if (∃ v : α → End K (Fin d → K),
          ∀ i, (L i).eval v = (R i).eval v) then 0 else 1 := by
  obtain ⟨a,ha,b,hb,c,hc,t,bound⟩ := bad
  have obs : Obstruction {a,b,c} (μ*μ) := ⟨a,by simp,b,by simp,c,by simp,t⟩
  obtain ⟨P,n,hP,tri,full,pos,law⟩ := matrix_cost hμ obs L R
  have sub : ({a,b,c} : Set ℝ) ⊆ S :=
    Set.insert_subset_iff.mpr ⟨ha,Set.insert_subset_iff.mpr ⟨hb,Set.singleton_subset_iff.mpr hc⟩⟩
  exact ⟨P,n,fun x y ne => sub (hP x y ne),bounded_resolved P hρ t bound hP,
    tri,full,pos,law⟩

theorem local_profile_iff (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ) (bad : LocalObstruction S (μ*μ) ρ)
    (D : ∀ (K : Type), [Field K] → ℕ → Prop) :
    (∃ (P : Input 1) (n : ℕ), P.onScales S ∧ P.resolved ρ ∧ P.strongTriangle ∧ P.closedRanges ∧ 0 < n ∧
      ∀ (K : Type) [Field K], P.rate hμ K = n ∧
        ∀ d : ℕ, 0 < d → (d ∈ P.attaining hμ K ↔ D K d)) ↔
    (∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L R : β → Expr α),
      ∀ (K : Type) [Field K] (d : ℕ), 0 < d →
        (D K d ↔ ∃ v : α → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v)) := by
  constructor
  · rintro ⟨P,n,_,_,_,_,_,h⟩
    obtain ⟨α,β,hα,hβ,L,R,heq⟩ := budget_equations P Nat.one_pos hμ n
    refine ⟨α,β,hα,hβ,L,R,?_⟩
    intro K _ d hd
    rw [← (h K).2 d hd,attaining_iff_budget P hμ K (h K).1 hd,heq K d]
  · rintro ⟨α,β,hα,hβ,L,R,heq⟩
    obtain ⟨P,n,hP,res,tri,closed,pos,law⟩ := local_matrix_cost hμ hρ bad L R
    refine ⟨P,n,hP,res,tri,closed,pos,?_⟩
    intro K _
    have rate : P.rate hμ K = n := by
      apply rate_of_gap
      intro d hd
      rw [law K d hd]
      split <;> omega
    refine ⟨rate,?_⟩
    intro d hd
    rw [attaining_iff_budget P hμ K rate hd, ← P.cost_le, law K d hd, heq K d hd]
    split <;> simp_all only [Nat.add_zero, le_refl, Nat.not_succ_le_self]

end ComponentCosts.Observations
