import ComponentCosts.Triple
import ComponentCosts.ClosedLevels
import ComponentCosts.RankFormula

/-! A dichotomy for the allowed positive distances, without assumptions
on the observation sets beyond nonemptiness and the singleton ranges. -/

namespace ComponentCosts.Observations

open Gadget ExactCost
open scoped Classical

variable {μ : ℝ} {S : Set ℝ}

/-- The deadline comparison on positive distances fails transitivity. -/
def Obstruction (S : Set ℝ) (q : ℝ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Triple q a b c

/-- An exact integral slope that works in every characteristic. -/
def Input.linearCost (P : Input 1) (hμ : 1 ≤ μ) : Prop :=
  ∃ n : ℕ, ∀ (K : Type) [Field K] (d r : ℕ),
    P.Budget hμ K d r ↔ n*d ≤ r

theorem rigidity (hμ : 1 ≤ μ) (no : ¬ Obstruction S (μ*μ)) (P : Input 1)
    (within : P.onScales S) : P.linearCost hμ := by
  let := P.metric
  let := P.fin
  let := Fintype.ofEquiv (Fin P.m) (P.loc.trans (Equiv.prodUnique P.X (Fin 1)))
  have hq := one_le_mul_of_one_le_of_one_le hμ hμ
  have closed : ∀ x y u v w z : P.X, dist u v ≤ (μ*μ) * dist x y →
      dist w z ≤ (μ*μ) * dist u v → dist w z ≤ (μ*μ) * dist x y := by
    apply scales_closed hq
    rintro ⟨a,b,c,⟨x,y,ea⟩,⟨u,v,eb⟩,⟨w,z,ec⟩,ha,hab,hbc,h1,h2,h3⟩
    have positive (x y : P.X) {t : ℝ} (e : dist x y = t) (p : 0 < t) : t ∈ S := by
      rw [← e]
      exact within x y (dist_pos.mp (e.symm ▸ p))
    have strict : 1 < μ*μ := by
      by_contra! h
      exact (not_le_of_gt hab) (h1.trans (mul_le_of_le_one_left ha.le h))
    exact no ⟨a,positive x y ea ha,b,positive u v eb (ha.trans hab),
      c,positive w z ec ((ha.trans hab).trans hbc),ha,hab,hbc,strict,h1,h2,h3⟩
  obtain ⟨G,order,fin,D,hD,levels⟩ := closed_levels P.R hq closed
  obtain ⟨n,hn⟩ := uniform_cost D hD
  refine ⟨n,?_⟩
  intro K _ d r
  change QuotientBudget P.R (components P.R P.loc K d) hμ r ↔ _
  rw [component_budget P.R P.loc K d P.point P.singleton hμ r,
    ← test_iff_timed P.R P.loc K d r hq,levels K d r,hn K d r]

private theorem one_lt_of_triple {a b c : ℝ} (hμ : 1 ≤ μ)
    (t : Triple (μ*μ) a b c) : 1 < μ := by
  rcases hμ.eq_or_lt with e | lt
  · have h := t.one
    rw [← e, one_mul] at h
    exact (lt_irrefl _ h).elim
  · exact lt

theorem prescribed (hμ : 1 ≤ μ) (bad : Obstruction S (μ*μ)) (M : AddSubmonoid ℕ) :
    ∃ (P : Input 1) (u : ℕ), P.onScales S ∧ P.strongTriangle ∧
      P.closedRanges ∧ 0 < u ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ K d r ↔ u*d < r ∨ (u*d = r ∧ d ∈ M)) := by
  obtain ⟨a,ha,b,hb,c,hc,t⟩ := bad
  obtain ⟨P,u,hP,tri,full,pos,law⟩ := ultra_realization M (one_lt_of_triple hμ t) t
  refine ⟨P,u,?_,tri,full,pos,law⟩
  intro x y ne
  have inc : ({a,b,c} : Set ℝ) ⊆ S :=
    Set.insert_subset_iff.mpr ⟨ha, Set.insert_subset_iff.mpr ⟨hb, Set.singleton_subset_iff.mpr hc⟩⟩
  exact inc (hP x y ne)

/-- Even testing only ultrametrics suffices to detect the obstruction. -/
theorem scale_dichotomy (S : Set ℝ) (hμ : 1 ≤ μ) :
    (¬ Obstruction S (μ*μ)) ↔
      ∀ P : Input 1, P.onScales S → P.strongTriangle → P.linearCost hμ := by
  refine ⟨fun no P h _ => rigidity hμ no P h,?_⟩
  intro all bad
  obtain ⟨P,u,hP,tri,_,_,law⟩ := prescribed hμ bad ⊥
  obtain ⟨n,hn⟩ := all P hP tri
  have h1 := (law ℚ 1 n (by decide)).mp ((hn ℚ 1 n).mpr (by simp))
  have h2 := (hn ℚ 2 (u*2+1)).mp
    ((law ℚ 2 (u*2+1) (by decide)).mpr (Or.inl (by omega)))
  simp at h1
  omega

theorem all_metrics (S : Set ℝ) (hμ : 1 ≤ μ) :
    (¬ Obstruction S (μ*μ)) ↔ ∀ P : Input 1, P.onScales S → P.linearCost hμ :=
  ⟨fun no => rigidity hμ no,
   fun all => (scale_dichotomy S hμ).mpr fun P h _ => all P h⟩

end ComponentCosts.Observations
