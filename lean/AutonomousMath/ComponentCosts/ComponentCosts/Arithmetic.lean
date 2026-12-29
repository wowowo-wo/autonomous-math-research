import ComponentCosts.Costs
import ComponentCosts.Commutator
import Mathlib.Algebra.Field.ZMod

/-! An ultrametric presentation cost can decide a system of matrix
equations, at every positive dimension and over all fields at once. -/

namespace ComponentCosts.Observations

open Module Slots
open scoped Classical

variable {μ : ℝ} {S : Set ℝ}

theorem matrix_budget (hμ : 1 ≤ μ) (bad : Obstruction S (μ*μ))
    {α β : Type} [Finite α] [Finite β] (L R : β → Expr α) :
    ∃ (P : Input 1) (n : ℕ), P.onScales S ∧ P.strongTriangle ∧
      P.closedRanges ∧ 0 < n ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ K d r ↔ n*d < r ∨ (n*d = r ∧
          ∃ v : α → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v)) := by
  obtain ⟨a,ha,b,hb,c,hc,t⟩ := bad
  have hm : 1 < μ := by
    rcases hμ.eq_or_lt with eq|lt
    · have h := t.one
      rw [← eq, one_mul] at h
      exact (lt_irrefl _ h).elim
    · exact lt
  obtain ⟨L',R',h⟩ := unsigned L R
  obtain ⟨G,hG,U,hu,fit⟩ := equation_normal_form L' R'
  obtain ⟨P,n,hP,ht,full,pos,law⟩ := ultra_gap hm t U hu
    (fun K _ d => ∃ v : α → End K (Fin d → K), Realizes L' R' 0 v)
    (fun K _ => (fit K).2)
  have inc : ({a,b,c} : Set ℝ) ⊆ S :=
    Set.insert_subset_iff.mpr ⟨ha,Set.insert_subset_iff.mpr ⟨hb,Set.singleton_subset_iff.mpr hc⟩⟩
  refine ⟨P,n,fun x y ne => inc (hP x y ne),ht,full,pos,?_⟩
  intro K _ d r hd
  rw [law K d r hd]
  simp only [h K (Fin d → K)]

theorem gap_eq {P : Input 1} (hμ : 1 ≤ μ) {K : Type} [Field K]
    (d u : ℕ) (p : Prop) [Decidable p]
    (law : ∀ r, P.Budget hμ K d r ↔ u < r ∨ (u = r ∧ p)) :
    P.cost hμ K d = u + if p then 0 else 1 := by
  have h (r : ℕ) := (P.cost_le hμ K d r).trans (law r)
  have goal := (h _).mp le_rfl
  split
  · rename_i hp
    exact le_antisymm ((h _).mpr (Or.inr ⟨rfl,hp⟩)) (by omega)
  · rename_i hp
    exact le_antisymm ((h _).mpr (Or.inl (by omega))) (by
      rcases goal with e | ⟨_,p'⟩
      · omega
      · exact (hp p').elim)

/-- Any finite system of integer noncommutative polynomial equations
can be tested by a one-relation gap on one ultrametric. -/
theorem matrix_cost (hμ : 1 ≤ μ) (bad : Obstruction S (μ*μ))
    {α β : Type} [Finite α] [Finite β] (L R : β → Expr α) :
    ∃ (P : Input 1) (n : ℕ), P.onScales S ∧ P.strongTriangle ∧
      P.closedRanges ∧ 0 < n ∧
      ∀ (K : Type) [Field K] (d : ℕ), 0 < d →
        P.cost hμ K d = n*d + if (∃ v : α → End K (Fin d → K),
          ∀ i, (L i).eval v = (R i).eval v) then 0 else 1 := by
  obtain ⟨P,n,hP,ht,full,pos,law⟩ := matrix_budget hμ bad L R
  exact ⟨P,n,hP,ht,full,pos,fun K _ d h => gap_eq hμ d _ _ (fun r => law K d r h)⟩

/-- One ultrametric detects the product of the characteristic and block
length conditions through an additive commutator. -/
theorem characteristic_cost (hμ : 1 ≤ μ) (bad : Obstruction S (μ*μ)) :
    ∃ (P : Input 1) (n : ℕ), P.onScales S ∧ P.strongTriangle ∧
      P.closedRanges ∧ 0 < n ∧
      ∀ (K : Type) [Field K] (d : ℕ), 0 < d →
        P.cost hμ K d = n*d + if (d : K) = 0 then 0 else 1 := by
  let L : Unit → Expr Bool := fun _ => .mul (.var false) (.var true)
  let R : Unit → Expr Bool := fun _ => .add (.mul (.var true) (.var false)) (.const 1)
  obtain ⟨P,n,hP,ht,full,pos,law⟩ := matrix_cost hμ bad L R
  refine ⟨P,n,hP,ht,full,pos,?_⟩
  intro K _ d hd
  have eq : (∃ v : Bool → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v) ↔
      (d : K) = 0 := by
    rw [← commutator_iff]
    simp only [L,R,Expr.eval,Int.cast_one]
    constructor
    · rintro ⟨v,h⟩
      exact ⟨v false,v true,h ()⟩
    · rintro ⟨A,B,h⟩
      exact ⟨fun b => if b then B else A,fun _ => h⟩
  rw [law K d hd, if_congr eq rfl rfl]

/-- The truth of a single integer equation in the field can control
the whole sequence, independently of dimension. -/
theorem integer_cost (hμ : 1 ≤ μ) (bad : Obstruction S (μ*μ)) (z : ℤ) :
    ∃ (P : Input 1) (n : ℕ), P.onScales S ∧ P.strongTriangle ∧
      P.closedRanges ∧ 0 < n ∧
      ∀ (K : Type) [Field K] (d : ℕ), 0 < d →
        P.cost hμ K d = n*d + if (z : K) = 0 then 0 else 1 := by
  let L : Unit → Expr Unit := fun _ => .const z
  let R : Unit → Expr Unit := fun _ => .const 0
  obtain ⟨P,n,hP,ht,full,pos,law⟩ := matrix_cost hμ bad L R
  refine ⟨P,n,hP,ht,full,pos,?_⟩
  intro K _ d hd
  let : NeZero d := ⟨hd.ne'⟩
  have eq : (∃ v : Unit → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v) ↔
      (z : K) = 0 := by
    simp only [L,R,Expr.eval,Int.cast_zero]
    have eq' : ((z : End K (Fin d → K)) = 0) ↔ (z : K) = 0 := by
      rw [← map_intCast (algebraMap K (End K (Fin d → K))),
        map_eq_zero_iff _ (algebraMap K (End K (Fin d → K))).injective]
    simpa using eq'
  rw [law K d hd, if_congr eq rfl rfl]

/-- Testing two fields at block size one on ultrametrics suffices to
detect all failures of universal field independence. -/
theorem field_independence_iff (S : Set ℝ) (hμ : 1 ≤ μ) :
    (¬ Obstruction S (μ*μ)) ↔
      ∀ P : Input 1, P.onScales S → P.strongTriangle →
        P.cost hμ ℚ 1 = P.cost hμ (ZMod 2) 1 := by
  constructor
  · intro no P within _
    obtain ⟨n, law⟩ := rigidity hμ no P within
    have eq (K : Type) [Field K] : P.cost hμ K 1 = n * 1 := by
      have h (r : ℕ) := (P.cost_le hμ K 1 r).trans (law K 1 r)
      exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
    exact (eq ℚ).trans (eq (ZMod 2)).symm
  · intro same bad
    obtain ⟨P,n,within,tri,_,_,law⟩ := integer_cost hμ bad 2
    have e := same P within tri
    have hq : ((2 : ℤ) : ℚ) ≠ 0 := by norm_num
    have hz : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [law ℚ 1 Nat.one_pos, law (ZMod 2) 1 Nat.one_pos,
      ite_eq_right hq, ite_eq_left hz] at e
    omega

end ComponentCosts.Observations
