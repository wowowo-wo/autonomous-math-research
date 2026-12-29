import ComponentCosts.Ultra
import ComponentCosts.Retime
import ComponentCosts.Gap

/-! Realization on a prescribed three-level ultrametric. -/

namespace ComponentCosts.Observations

open Gadget
open scoped Classical

/-- A failure of transitivity of the deadline comparison. -/
structure Triple (q a b c : ℝ) : Prop where
  pos : 0 < a
  ab : a < b
  bc : b < c
  one : 1 < q
  first : b ≤ q*a
  second : c ≤ q*b
  skip : q*a < c

def Input.onScales (P : Input 1) (S : Set ℝ) : Prop :=
  letI := P.metric
  ∀ x y : P.X, x ≠ y → dist x y ∈ S

def Input.strongTriangle (P : Input 1) : Prop :=
  letI := P.metric
  ∀ x y z : P.X, dist x z ≤ max (dist x y) (dist y z)

/-- The whole space is observed and every nonempty intersection is observed. -/
def Input.closedRanges (P : Input 1) : Prop :=
  (∃ i, P.R i = Set.univ) ∧ ∀ i j, (P.R i ∩ P.R j).Nonempty → ∃ k, P.R k = P.R i ∩ P.R j

variable {μ a b c : ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → Set ι)
    (hμ : 1 < μ) (t : Triple (μ*μ) a b c)

include hμ t in
theorem replace_lengths (K : Type) [Field K] (d r : ℕ) :
    Test (obs U) (ultra a b c) (μ*μ) K d r ↔
    Test (obs U) (Gadget.length (μ*μ)) (μ*μ) K d r := by
  have comp := Gadget.compare U t.pos t.ab t.bc (squared hμ) t.first t.second t.skip
  constructor
  · apply retime _ _ _ _ _ _ t.one.le (length_nn t.one) length_sym (by simp [Gadget.length])
    intro x y
    exact (comp x y).imp_right fun h u v => (h u v).mpr
  · apply retime _ _ _ _ _ _ t.one.le (ultra_nonneg t.pos t.ab t.bc)
      (ultra_symm a b c) (by simp [ultra])
    intro x y
    exact (comp x y).imp_right fun h u v => (h u v).mp

include hμ t in
theorem ultra_code (hu : ∀ i, i ∉ U i) :
    ∃ P : Input 1, P.onScales {a,b,c} ∧ P.strongTriangle ∧
      P.m = 3 * Fintype.card ι + 2 ∧ P.closedRanges ∧
      ∀ (K : Type) [Field K] (d r : ℕ), P.Budget hμ.le K d r ↔
        ∃ s, (6 * Fintype.card ι + 1)*d + s ≤ r ∧ LinearBroadcast K U d s := by
  let : MetricSpace (Vertex ι) := ultraMetric t.pos t.ab t.bc
  let loc := (Fintype.equivFin (Vertex ι)).symm.trans
    (Equiv.prodUnique (Vertex ι) (Fin 1)).symm
  let P : Input 1 := { model U hμ with metric := ultraMetric t.pos t.ab t.bc }
  refine ⟨P,?_,strong t.pos t.ab t.bc,(gadget_sizes ι).1,⟨⟨Query.full,rfl⟩,obs_closed U⟩,?_⟩
  · change ∀ x y : Vertex ι, x ≠ y → ultra a b c x y ∈ ({a,b,c} : Set ℝ)
    intro x y ne
    simp only [ultra, ite_eq_right ne]
    split_ifs <;> simp
  · intro K _ d r
    change QuotientBudget (obs U) (components (obs U) loc K d) hμ.le r ↔ _
    rw [component_budget (obs U) loc K d Query.single (fun _ => rfl) hμ.le r,
      ← test_iff_timed (obs U) loc K d r t.one.le]
    change Test (obs U) (ultra a b c) (μ*μ) K d r ↔ _
    rw [replace_lengths U hμ t K d r, ← (gadget_sizes ι).2]
    simp only [broadcast_iff hu]
    exact ⟨lower U hu t.one K d r,upper U hu t.one K d r⟩
end

/-- As the field and block size vary, a single instance records the
truth table of the decision by a difference of one relation. -/
theorem ultra_gap (hμ : 1 < μ) (t₀ : Triple (μ*μ) a b c) {G : Type} [Finite G] (U : G → Set G)
    (hu : ∀ i, i ∉ U i) (D : ∀ (K : Type), [Field K] → ℕ → Prop)
    (test : ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
      (LinearBroadcast K U d r ↔ 3*d < r ∨ (3*d = r ∧ D K d))) :
    ∃ (P : Input 1) (u : ℕ), P.onScales {a,b,c} ∧ P.strongTriangle ∧ P.closedRanges ∧ 0 < u ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ.le K d r ↔ u*d < r ∨ (u*d = r ∧ D K d)) := by
  let := Fintype.ofFinite G
  obtain ⟨P,hP,hT,_,full,h⟩ := ultra_code U hμ t₀ hu
  let t := 6 * Fintype.card G + 1
  refine ⟨P,t+3,hP,hT,full,by omega,?_⟩
  intro K _ d r hd
  rw [h K d r,Nat.add_mul t 3 d]
  change (∃ s, t*d + s ≤ r ∧ LinearBroadcast K U d s) ↔ _
  simp only [test K d _ hd]
  constructor
  · rintro ⟨s,hs,h'⟩
    rcases h' with lt|⟨e,p⟩
    · exact Or.inl (by omega)
    · by_cases eq : t*d + 3*d = r
      · exact Or.inr ⟨eq,p⟩
      · exact Or.inl (by omega)
  · rintro (lt|⟨eq,p⟩)
    · exact ⟨3*d+1,by omega,Or.inl (by omega)⟩
    · exact ⟨3*d,eq.le,Or.inr ⟨rfl,p⟩⟩

/-- This is a decision reduction. The output depends on the budget but
not on the field or the block length. No restriction on the input
ranges beyond nonemptiness and availability of singletons is needed. -/
theorem ultra_budget {l : ℕ} {c₀ : ℝ} (Q : Input l) (hb : 0 < l)
    (hc : 1 ≤ c₀) (k : ℕ) (hμ : 1 < μ) (t₀ : Triple (μ*μ) a b c) :
    ∃ (P : Input 1) (u : ℕ), P.onScales {a,b,c} ∧ P.strongTriangle ∧ P.closedRanges ∧ 0 < u ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ.le K d r ↔ u*d < r ∨ (u*d = r ∧ Q.Budget hc K d (k*d))) := by
  obtain ⟨G,fin,U,hu,h⟩ := Q.to_code hb hc k
  exact ultra_gap hμ t₀ U hu (fun K _ d => Q.Budget hc K d (k*d)) (fun K _ => (h K).2)

/-- All additive submonoids occur, uniformly across fields. -/
theorem ultra_realization (M : AddSubmonoid ℕ) (hμ : 1 < μ) (t₀ : Triple (μ*μ) a b c) :
    ∃ (P : Input 1) (u : ℕ), P.onScales {a,b,c} ∧ P.strongTriangle ∧ P.closedRanges ∧ 0 < u ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ.le K d r ↔ u*d < r ∨ (u*d = r ∧ d ∈ M)) := by
  obtain ⟨G,fin,U,hu,h⟩ := broadcast_realization M
  exact ultra_gap hμ t₀ U hu (fun _ _ d => d ∈ M) h

end ComponentCosts.Observations
