import Definitions.Def_ryo4376Layouts
import Definitions.Def_TCS500_D_Graphs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sion

section Unit6
-- ryo.PlaneDrawingBridge
open scoped Classical

namespace ryo.PlaneDrawingBridge

/-- Simple graph associated with an official Boolean graph. -/
def graph {n : ℕ} (g : AtlasA.Graph n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => g u v = true

def position {n : ℕ} (p : Fin n → ℝ × ℝ) (u : Fin n) : ℂ :=
  ⟨(p u).1, (p u).2⟩

/-- Exact three-clause shape of PaperLib's straight-line drawing predicate. -/
def IsStraightLinePlanarDrawing {n : ℕ}
    (G : SimpleGraph (Fin n)) (pos : Fin n → ℂ) : Prop :=
  Function.Injective pos ∧
    (∀ ⦃u v : Fin n⦄, G.Adj u v → ∀ w : Fin n,
      pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    (∀ ⦃u v u' v' : Fin n⦄, G.Adj u v → G.Adj u' v' →
      s(u, v) ≠ s(u', v') →
      Disjoint (openSegment ℝ (pos u) (pos v))
        (openSegment ℝ (pos u') (pos v')))

private theorem adj_iff {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (u v : Fin n) :
    (graph g).Adj u v ↔ g u v = true := by
  rw [graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [hg.2 u v] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro huv
    subst v
    simp [hg.1 u] at h

private theorem mem_undirectedList_iff_u6 {n : ℕ} (g : AtlasA.Graph n)
    (u v : Fin n) :
    (u, v) ∈ AtlasA.undirectedList g ↔ u < v ∧ g u v = true := by
  simp [AtlasA.undirectedList, AtlasA.arcList, and_comm]

private theorem mem_openSegment_iff {n : ℕ} (p : Fin n → ℝ × ℝ)
    (u v : Fin n) (z : ℂ) :
    z ∈ openSegment ℝ (position p u) (position p v) ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        z.re = (1 - t) * (p u).1 + t * (p v).1 ∧
        z.im = (1 - t) * (p u).2 + t * (p v).2 := by
  rw [openSegment_eq_image]
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t, ht0, ht1, ?_, ?_⟩
    · simp [position]
    · simp [position]
  · rintro ⟨t, ht0, ht1, hre, him⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    apply Complex.ext <;> simp [position, hre, him]

private theorem position_injective {n : ℕ} (p : Fin n → ℝ × ℝ)
    (hp : Function.Injective p) : Function.Injective (position p) := by
  intro u v h
  apply hp
  apply Prod.ext
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private def orderedEdge {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

private theorem orderedEdge_mem {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) {u v : Fin n} (h : (graph g).Adj u v) :
    orderedEdge u v ∈ AtlasA.undirectedList g := by
  have h' := (adj_iff g hg u v).mp h
  unfold orderedEdge
  split_ifs with huv
  · exact (mem_undirectedList_iff_u6 g u v).mpr ⟨huv, h'⟩
  · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) h.ne.symm
    exact (mem_undirectedList_iff_u6 g v u).mpr
      ⟨hvu, by simpa [hg.2 u v] using h'⟩

private theorem orderedEdge_sym2 {n : ℕ} (u v : Fin n) :
    s((orderedEdge u v).1, (orderedEdge u v).2) = s(u, v) := by
  unfold orderedEdge
  split_ifs
  · rfl
  · exact Sym2.eq_swap

private theorem orderedEdge_ne {n : ℕ} {u v a b : Fin n}
    (h : s(u, v) ≠ s(a, b)) : orderedEdge u v ≠ orderedEdge a b := by
  intro heq
  apply h
  calc
    s(u, v) = s((orderedEdge u v).1, (orderedEdge u v).2) :=
      (orderedEdge_sym2 u v).symm
    _ = s((orderedEdge a b).1, (orderedEdge a b).2) := by rw [heq]
    _ = s(a, b) := orderedEdge_sym2 a b

private theorem orderedEdge_segment {n : ℕ} (p : Fin n → ℝ × ℝ)
    (u v : Fin n) :
    openSegment ℝ (position p u) (position p v) =
      openSegment ℝ (position p (orderedEdge u v).1)
        (position p (orderedEdge u v).2) := by
  unfold orderedEdge
  split_ifs
  · rfl
  · exact openSegment_symm ℝ _ _

/-- The official plane witness yields a drawing satisfying exactly PaperLib's
three straight-line drawing clauses. -/
theorem straightLineDrawing_of_plane {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hplane : AtlasA.plane g) :
    ∃ pos : Fin n → ℂ, IsStraightLinePlanarDrawing (graph g) pos := by
  rcases hplane with ⟨p, hp, hn, hc⟩
  refine ⟨position p, position_injective p hp, ?_, ?_⟩
  · intro u v huv w hw
    let e := orderedEdge u v
    have he : e ∈ AtlasA.undirectedList g := orderedEdge_mem g hg huv
    have hno := hn e he w
    apply hno
    have hseg : position p w ∈
        openSegment ℝ (position p e.1) (position p e.2) := by
      rw [orderedEdge_segment p u v] at hw
      exact hw
    exact (mem_openSegment_iff p e.1 e.2 (position p w)).mp hseg
  · intro u v a b huv hab hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    let e := orderedEdge u v
    let f := orderedEdge a b
    have he : e ∈ AtlasA.undirectedList g := orderedEdge_mem g hg huv
    have hf : f ∈ AtlasA.undirectedList g := orderedEdge_mem g hg hab
    have hef : e ≠ f := orderedEdge_ne hne
    apply hc e he f hf hef
    refine ⟨(z.re, z.im), ?_, ?_⟩
    · have hz : z ∈ openSegment ℝ (position p e.1) (position p e.2) := by
        rw [orderedEdge_segment p u v] at hz1
        exact hz1
      exact (mem_openSegment_iff p e.1 e.2 z).mp hz
    · have hz : z ∈ openSegment ℝ (position p f.1) (position p f.2) := by
        rw [orderedEdge_segment p a b] at hz2
        exact hz2
      exact (mem_openSegment_iff p f.1 f.2 z).mp hz

private def edgePairs {n : ℕ} (g : AtlasA.Graph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ g e.1 e.2 = true

private theorem mem_edgePairs {n : ℕ} (g : AtlasA.Graph n) (e : Fin n × Fin n) :
    e ∈ edgePairs g ↔ e.1 < e.2 ∧ g e.1 e.2 = true := by
  simp [edgePairs]

private theorem edgeFinset_eq_image {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) :
    (graph g).edgeFinset = (edgePairs g).image (fun e => s(e.1, e.2)) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.mem_image, mem_edgePairs]
    constructor
    · intro huv
      have hgv := (adj_iff g hg u v).mp huv
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact ⟨(u, v), ⟨hlt, hgv⟩, rfl⟩
      · exact (huv.ne heq).elim
      · refine ⟨(v, u), ⟨hgt, ?_⟩, ?_⟩
        · simpa [hg.2 u v] using hgv
        · exact Sym2.eq_swap
    · rintro ⟨⟨a, b⟩, ⟨hab, hgab⟩, he⟩
      have hab' : (graph g).Adj a b := (adj_iff g hg a b).mpr hgab
      exact ((graph g).adj_congr_of_sym2 he).mp hab'

private theorem edgePairs_sym2_injOn {n : ℕ} (g : AtlasA.Graph n) :
    Set.InjOn (fun e : Fin n × Fin n => s(e.1, e.2))
      (edgePairs g : Set (Fin n × Fin n)) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  have hablt := ((mem_edgePairs g (a, b)).mp hab).1
  have hcdlt := ((mem_edgePairs g (c, d)).mp hcd).1
  rcases Sym2.mk_eq_mk_iff.mp he with h | h
  · exact h
  · have hac : a = d := congrArg Prod.fst h
    have hbc : b = c := congrArg Prod.snd h
    have hdc : d < c := by simpa only [hac, hbc] using hablt
    exact (lt_asymm hdc hcdlt).elim

/-- The graph conversion preserves the number of undirected edges. -/
theorem edgeSet_ncard_eq_edges {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) : (graph g).edgeSet.ncard = AtlasA.edges g := by
  classical
  change (graph g).edgeSet.ncard = (edgePairs g).card
  rw [← (graph g).coe_edgeFinset, Set.ncard_coe_finset,
    edgeFinset_eq_image g hg, Finset.card_image_of_injOn (edgePairs_sym2_injOn g)]

end ryo.PlaneDrawingBridge
end Unit6

section Unit46
-- PlaneEuler433.RotationCore
/-
Adapted for Lean 4.33.1 from formal-papers/PaperLib/Combinatorics (Apache-2.0).
StructuralDecomposition/ThomassenPlanarMap.lean 53–61 and
GraphMinor/PlanarClosedWalk/RotationMap.lean 34–1203.
Changes: combine the dart reversal helper and the rotation core, replace imports,
drop later Euler inequality and heredity, use a non-module file.
-/








namespace SimpleGraph
open Equiv in
def dartSymmPerm {V : Type*} (G : SimpleGraph V) : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

@[simp]
theorem dartSymmPerm_apply {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    G.dartSymmPerm d = d.symm := rfl

/-! ### 1. Permutation Cycle-Count Algebra -/

section PermOrbitCount

variable {α : Type*}

/-- Number of cycles (orbits) of a permutation `f : Equiv.Perm α`. -/
noncomputable def permOrbitCount (f : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f))

lemma permOrbitCount_def (f : Equiv.Perm α) :
    permOrbitCount f = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := rfl

/-- Orbit count is invariant under conjugation by an equivalence. -/
theorem permOrbitCount_congr {β : Type*} (e : α ≃ β) (f : Equiv.Perm α) :
    permOrbitCount (e.permCongr f) = permOrbitCount f := by
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.map' e.symm fun x y h ↦ ?_) ⟨?_, ?_⟩
  · rcases h with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have h1 : (e.permCongr f) ^ k = e.permCongr (f ^ k) :=
      (map_zpow (Equiv.permCongrHom e) f k).symm
    rw [h1]; simp [Equiv.permCongr_apply]
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hq
    apply Quotient.sound
    rcases Quotient.exact h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (e.permCongr f) ^ k = e.permCongr (f ^ k) :=
      (map_zpow (Equiv.permCongrHom e) f k).symm
    rw [h1]; simp [Equiv.permCongr_apply, hk]
  · intro q
    refine Quotient.inductionOn q fun x ↦ ⟨⟦e x⟧, Quotient.sound (by simp)⟩

/-- Orbit count of the identity permutation equals `Nat.card α`. -/
@[simp] theorem permOrbitCount_one : permOrbitCount (1 : Equiv.Perm α) = Nat.card α := by
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.lift id fun _ _ h ↦ Equiv.Perm.sameCycle_one.mp h)
    ⟨?_, fun x ↦ ⟨⟦x⟧, rfl⟩⟩
  intro q₁ q₂ hq
  exact Quotient.inductionOn₂ q₁ q₂
    (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_one.mpr h)) hq

/-- Adding a `2`-cycle `{a, b}` disjoint from `S` increases the orbit count by `1`. -/
theorem permOrbitCount_add_twoCycle [Finite α] (f : Equiv.Perm α) {S : Set α}
    (hS : ∀ x, f x ∈ S ↔ x ∈ S) {a b : α} (hab : f a = b) (hba : f b = a)
    (huniv : S = ({a, b} : Set α)ᶜ) :
    permOrbitCount f = permOrbitCount (f.subtypePerm hS) + 1 := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let QS := Quotient (Equiv.Perm.SameCycle.setoid (f.subtypePerm hS))
  have _ : Finite Q := Quotient.finite _
  have _ : Finite QS := Quotient.finite _
  have haS : a ∉ S := by rw [huniv]; simp
  have hbS : b ∉ S := by rw [huniv]; simp
  have hpow_ab : ∀ k : ℤ, (f ^ k) a = a ∨ (f ^ k) a = b := by
    intro k
    have hnat : ∀ n : ℕ, (f ^ n) a = a ∨ (f ^ n) a = b := by
      intro n; induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hab
        · exact Or.inl hba
    have hinv_a : f⁻¹ a = b := (Equiv.Perm.inv_eq_iff_eq).mpr hba.symm
    have hinv_b : f⁻¹ b = a := (Equiv.Perm.inv_eq_iff_eq).mpr hab.symm
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have hneg : ∀ m : ℕ, ((f⁻¹) ^ m) a = a ∨ ((f⁻¹) ^ m) a = b := by
        intro m; induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hinv_a
          · exact Or.inl hinv_b
      simpa [zpow_negSucc, inv_pow] using hneg (n + 1)
  let ι : QS ⊕ Unit → Q := Sum.elim
    (Quotient.map' Subtype.val fun _ _ h ↦ Equiv.Perm.sameCycle_subtypePerm.mp h)
    (fun _ ↦ ⟦a⟧)
  have hbij : Function.Bijective ι := by
    refine ⟨?_, ?_⟩
    · rintro (q₁ | ⟨⟩) (q₂ | ⟨⟩) h
      · refine Quotient.inductionOn₂ q₁ q₂ (fun _ _ hxy ↦ ?_) h
        exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr
          (Quotient.exact hxy)))
      · refine Quotient.inductionOn q₁ (fun x hx ↦ ?_) h
        obtain ⟨k, hk⟩ := (Quotient.exact hx).symm
        rcases hpow_ab k with h1 | h1
        · exact (haS (h1 ▸ hk ▸ x.2)).elim
        · exact (hbS (h1 ▸ hk ▸ x.2)).elim
      · refine Quotient.inductionOn q₂ (fun y hy ↦ ?_) h
        obtain ⟨k, hk⟩ := Quotient.exact hy
        rcases hpow_ab k with h1 | h1
        · exact (haS (h1 ▸ hk ▸ y.2)).elim
        · exact (hbS (h1 ▸ hk ▸ y.2)).elim
      · rfl
    · intro q
      refine Quotient.inductionOn q fun x ↦ ?_
      by_cases hxa : x = a
      · exact ⟨Sum.inr (), by subst hxa; rfl⟩
      · by_cases hxb : x = b
        · exact ⟨Sum.inr (), by subst hxb; exact Quotient.sound ⟨1, by simpa using hab⟩⟩
        · have hxS : x ∈ S := by rw [huniv]; simp [hxa, hxb]
          exact ⟨Sum.inl ⟦⟨x, hxS⟩⟧, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective ι hbij)
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
  exact hcard.symm

/-- Minimal positive iterate hitting `y` from `x` in a finite permutation orbit. -/
private lemma exists_min_pos_pow_eq [Finite α] {f : Equiv.Perm α} {x y : α}
    (h : f.SameCycle x y) (hne : x ≠ y) :
    ∃ m : ℕ, 0 < m ∧ (f ^ m) x = y ∧
      ∀ k : ℕ, 0 < k → k < m → (f ^ k) x ≠ x ∧ (f ^ k) x ≠ y := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (f ^ n) x = y := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact (hne hn).elim
    · exact ⟨n, hpos, hn⟩
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
  refine ⟨m, hm_pos, hm_eq, fun k hk_pos hk_lt ↦
    ⟨?_, fun hky ↦ Nat.find_min hex hk_lt ⟨hk_pos, hky⟩⟩⟩
  intro hkx
  have hsub : (f ^ (m - k)) x = y := by
    have hadd : k + (m - k) = m := Nat.add_sub_of_le hk_lt.le
    calc (f ^ (m - k)) x = (f ^ (m - k)) ((f ^ k) x) := by rw [hkx]
      _ = (f ^ (m - k + k)) x := by rw [pow_add, Equiv.Perm.mul_apply]
      _ = (f ^ m) x := by rw [Nat.add_comm, hadd]
      _ = y := hm_eq
  exact Nat.find_min hex (Nat.sub_lt hm_pos hk_pos) ⟨Nat.sub_pos_of_lt hk_lt, hsub⟩

/-- Orbit description of `Equiv.swap a b * f` when `a ≠ b` lie in the same cycle of `f`:
the single `f`-cycle splits cleanly into two disjoint `(swap a b * f)`-cycles. -/
theorem swap_mul_split_orbits [Finite α] [DecidableEq α] {f : Equiv.Perm α} {a b : α}
    (hne : a ≠ b) (hsc : f.SameCycle a b) :
    let f' := Equiv.swap a b * f
    ¬ f'.SameCycle a b ∧
    (∀ x, f.SameCycle a x ↔ f'.SameCycle a x ∨ f'.SameCycle b x) ∧
    (∀ x y, ¬ f.SameCycle a x → (f'.SameCycle x y ↔ f.SameCycle x y)) := by
  intro f'
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow_eq hsc hne
  obtain ⟨n, hn_pos, hn_eq, hn_min⟩ := exists_min_pos_pow_eq hsc.symm hne.symm
  have hiter : ∀ (u v : α) (L : ℕ), 0 < L → (f ^ L) u = v →
      Equiv.swap a b v = u →
      (∀ z, z ≠ u → z ≠ v → Equiv.swap a b z = z) →
      (∀ k, 0 < k → k < L → (f ^ k) u ≠ u ∧ (f ^ k) u ≠ v) →
      (∀ k, (f' ^ k) u = (f ^ (k % L)) u) ∧
        (∀ x, f'.SameCycle u x ↔ ∃ k < L, (f ^ k) u = x) := by
    intro u v L hL_pos hL_eq hsw hfix hL_min
    have hstep : ∀ k, k < L → (f' ^ k) u = (f ^ k) u := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkL
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hkL)]
        have hne_uv := hL_min (k + 1) (Nat.succ_pos k) hkL
        have hfk : f ((f ^ k) u) = (f ^ (k + 1)) u := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) u)) = (f ^ (k + 1)) u
        rw [hfk]
        exact hfix _ hne_uv.1 hne_uv.2
    have hper : (f' ^ L) u = u := by
      cases L with
      | zero => omega
      | succ L' =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep L' (Nat.lt_succ_self L')]
        have hfk : f ((f ^ L') u) = (f ^ (L' + 1)) u := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ L') u)) = u
        rw [hfk, hL_eq, hsw]
    have hmod : ∀ k : ℕ, (f' ^ k) u = (f ^ (k % L)) u := by
      intro k
      have hmul : ∀ q : ℕ, (f' ^ (L * q)) u = u := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
      have hdiv : k = k % L + L * (k / L) := by
        have := Nat.div_add_mod k L; omega
      conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul (k / L)]
      exact hstep (k % L) (Nat.mod_lt k hL_pos)
    refine ⟨hmod, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
    · obtain ⟨k, hk⟩ := hx.exists_nat_pow_eq
      exact ⟨k % L, Nat.mod_lt k hL_pos, (hmod k).symm.trans hk⟩
    · rintro ⟨k, hkL, rfl⟩
      exact ⟨(k : ℤ), by simpa using hstep k hkL⟩
  have ha_orb := hiter a b m hm_pos hm_eq (Equiv.swap_apply_right a b)
    (fun _ h1 h2 ↦ Equiv.swap_apply_of_ne_of_ne h1 h2) hm_min
  have hb_orb := hiter b a n hn_pos hn_eq (Equiv.swap_apply_left a b)
    (fun _ h1 h2 ↦ Equiv.swap_apply_of_ne_of_ne h2 h1) hn_min
  have hnot_sc : ¬ f'.SameCycle a b := by
    intro h
    obtain ⟨k, hkm, hkeq⟩ := (ha_orb.2 b).mp h
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hne hkeq
    · exact (hm_min k hkpos hkm).2 hkeq
  have hmem_iff : ∀ x, f.SameCycle a x ↔ f'.SameCycle a x ∨ f'.SameCycle b x := by
    intro x; constructor
    · intro hax
      obtain ⟨r, hr⟩ := hax.exists_nat_pow_eq
      have hper_f : (f ^ (m + n)) a = a := by
        rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hm_eq, hn_eq]
      have hmul_f : ∀ q : ℕ, (f ^ ((m + n) * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper_f, ih]
      have hr' : (f ^ (r % (m + n))) a = x := by
        have hdiv : r = r % (m + n) + (m + n) * (r / (m + n)) := by
          have := Nat.div_add_mod r (m + n); omega
        rw [← hr]; conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul_f]
      have hlt : r % (m + n) < m + n := Nat.mod_lt r (by omega)
      by_cases hrm : r % (m + n) < m
      · exact Or.inl ((ha_orb.2 x).mpr ⟨r % (m + n), hrm, hr'⟩)
      · refine Or.inr ((hb_orb.2 x).mpr ⟨r % (m + n) - m, by omega, ?_⟩)
        rw [← hm_eq, ← Equiv.Perm.mul_apply, ← pow_add]
        have : r % (m + n) - m + m = r % (m + n) := by omega
        rwa [this]
    · rintro (hax | hbx)
      · obtain ⟨k, -, rfl⟩ := (ha_orb.2 x).mp hax
        exact ⟨(k : ℤ), by simp⟩
      · obtain ⟨k, -, rfl⟩ := (hb_orb.2 x).mp hbx
        exact hsc.trans ⟨(k : ℤ), by simp⟩
  have houtside : ∀ x y, ¬ f.SameCycle a x → (f'.SameCycle x y ↔ f.SameCycle x y) := by
    intro x y hnot
    have hpow_eq : ∀ k : ℕ, (f' ^ k) x = (f ^ k) x := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hfk : f ((f ^ k) x) = (f ^ (k + 1)) x := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) x)) = (f ^ (k + 1)) x
        rw [hfk]
        have hna : (f ^ (k + 1)) x ≠ a := fun h ↦
          hnot (Equiv.Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩)
        have hnb : (f ^ (k + 1)) x ≠ b := fun h ↦
          hnot (hsc.trans
            (Equiv.Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩))
        exact Equiv.swap_apply_of_ne_of_ne hna hnb
    constructor
    · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by simpa [hpow_eq k] using hk⟩
    · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by simpa [← hpow_eq k] using hk⟩
  exact ⟨hnot_sc, hmem_iff, houtside⟩

/-- Multiplying a permutation by a transposition of two distinct elements in the same cycle
increases the orbit count by `1`. -/
theorem permOrbitCount_swap_mul_of_sameCycle [Finite α] [DecidableEq α] {f : Equiv.Perm α}
    {a b : α} (hne : a ≠ b) (hsc : f.SameCycle a b) :
    permOrbitCount (Equiv.swap a b * f) = permOrbitCount f + 1 := by
  classical
  let f' := Equiv.swap a b * f
  obtain ⟨hnot_sc, hmem, hout⟩ := swap_mul_split_orbits hne hsc
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let Q' := Quotient (Equiv.Perm.SameCycle.setoid f')
  have _ : Finite Q := Quotient.finite _
  have _ : Finite Q' := Quotient.finite _
  let mapQ : Q → Q' := Quotient.lift
    (fun x ↦ if f.SameCycle a x then (⟦a⟧ : Q') else (⟦x⟧ : Q'))
    (fun x y hxy ↦ by
      by_cases hx : f.SameCycle a x
      · have hy : f.SameCycle a y := hx.trans hxy
        simp [hx, hy]
      · have hy : ¬ f.SameCycle a y := fun hy ↦ hx (hy.trans hxy.symm)
        simp only [hx, hy, ↓reduceIte]
        exact Quotient.sound ((hout x y hx).mpr hxy))
  let ι : Q ⊕ Unit → Q' := Sum.elim mapQ (fun _ ↦ ⟦b⟧)
  have hbij : Function.Bijective ι := by
    refine ⟨?_, ?_⟩
    · rintro (q₁ | ⟨⟩) (q₂ | ⟨⟩) h
      · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) h
        simp only [ι, Sum.elim_inl, mapQ, Quotient.lift_mk] at hxy
        by_cases hx : f.SameCycle a x <;> by_cases hy : f.SameCycle a y
        · exact congrArg Sum.inl (Quotient.sound (hx.symm.trans hy))
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact (hy ((hmem y).mpr (Or.inl (Quotient.exact hxy)))).elim
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact (hx ((hmem x).mpr (Or.inl (Quotient.exact hxy).symm))).elim
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact congrArg Sum.inl (Quotient.sound ((hout x y hx).mp (Quotient.exact hxy)))
      · refine Quotient.inductionOn q₁ (fun x hx ↦ ?_) h
        simp only [ι, Sum.elim_inl, Sum.elim_inr, mapQ, Quotient.lift_mk] at hx
        by_cases hax : f.SameCycle a x
        · simp only [hax, ↓reduceIte] at hx
          exact (hnot_sc (Quotient.exact hx)).elim
        · simp only [hax, ↓reduceIte] at hx
          exact (hax ((hmem x).mpr (Or.inr (Quotient.exact hx).symm))).elim
      · refine Quotient.inductionOn q₂ (fun y hy ↦ ?_) h
        simp only [ι, Sum.elim_inl, Sum.elim_inr, mapQ, Quotient.lift_mk] at hy
        by_cases hay : f.SameCycle a y
        · simp only [hay, ↓reduceIte] at hy
          exact (hnot_sc (Quotient.exact hy).symm).elim
        · simp only [hay, ↓reduceIte] at hy
          exact (hay ((hmem y).mpr (Or.inr (Quotient.exact hy)))).elim
      · rfl
    · intro q'
      refine Quotient.inductionOn q' fun x ↦ ?_
      by_cases hax : f.SameCycle a x
      · rcases (hmem x).mp hax with h1 | h2
        · exact ⟨Sum.inl ⟦a⟧, by
            simp only [ι, Sum.elim_inl, mapQ, Quotient.lift_mk, Equiv.Perm.SameCycle.rfl,
              ↓reduceIte]
            exact Quotient.sound h1⟩
        · exact ⟨Sum.inr (), Quotient.sound h2⟩
      · exact ⟨Sum.inl ⟦x⟧, by simp [ι, mapQ, hax]⟩
  have hcard := Nat.card_congr (Equiv.ofBijective ι hbij)
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
  exact hcard.symm

/-- Multiplying a permutation by a transposition of two elements in different cycles merges those
two cycles and decreases the orbit count by `1`. -/
theorem permOrbitCount_swap_mul_of_not_sameCycle [Finite α] [DecidableEq α] {f : Equiv.Perm α}
    {a b : α} (hnot : ¬ f.SameCycle a b) :
    permOrbitCount (Equiv.swap a b * f) + 1 = permOrbitCount f ∧
      (Equiv.swap a b * f).SameCycle a b := by
  classical
  have hne : a ≠ b := fun h ↦ hnot (h ▸ Equiv.Perm.SameCycle.rfl)
  let g := Equiv.swap a b * f
  have hfg : Equiv.swap a b * g = f := by
    simp [g, ← mul_assoc]
  have hgab : g.SameCycle a b := by
    have hex : ∃ n : ℕ, 0 < n ∧ (f ^ n) a = a := by
      have hord : 0 < orderOf f := orderOf_pos f
      exact ⟨orderOf f, hord, by rw [pow_orderOf_eq_one]; rfl⟩
    let L := Nat.find hex
    obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hex
    have hstep : ∀ k, k < L → (g ^ k) a = (f ^ k) a := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkL
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hkL)]
        have hfk : f ((f ^ k) a) = (f ^ (k + 1)) a := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) a)) = (f ^ (k + 1)) a
        rw [hfk]
        have hna : (f ^ (k + 1)) a ≠ a := fun h ↦ Nat.find_min hex hkL ⟨Nat.succ_pos k, h⟩
        have hnb : (f ^ (k + 1)) a ≠ b := fun h ↦
          hnot ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩
        exact Equiv.swap_apply_of_ne_of_ne hna hnb
    refine ⟨(L : ℤ), ?_⟩
    cases hL : L with
    | zero => omega
    | succ L' =>
      change (g ^ (L' + 1)) a = b
      rw [pow_succ', Equiv.Perm.mul_apply, hstep L' (by omega)]
      have hfk : f ((f ^ L') a) = (f ^ (L' + 1)) a := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      change Equiv.swap a b (f ((f ^ L') a)) = b
      rw [hfk, ← hL, hL_eq, Equiv.swap_apply_left]
  have hcnt := permOrbitCount_swap_mul_of_sameCycle hne hgab
  rw [hfg] at hcnt
  exact ⟨hcnt.symm, hgab⟩

end PermOrbitCount

/-! ### 2. Combinatorial Rotation Systems on Simple Graphs -/

section RotationSchemeDefs

variable {V W : Type*}

@[simp] lemma dartSymmPerm_symm (G : SimpleGraph V) :
    (dartSymmPerm G).symm = dartSymmPerm G := rfl

/-- A *combinatorial rotation system* on a simple graph `G` is a permutation `rot` of `G.Dart`
preserving source vertices and acting transitively on the outgoing darts at every vertex. -/
@[ext]
structure RotationScheme (G : SimpleGraph V) where
  /-- Cyclic permutation of outgoing darts at each vertex. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the source vertex of every dart. -/
  fst_rot : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- `rot` acts transitively on outgoing darts with the same source vertex. -/
  sameCycle_of_fst_eq : ∀ {d₁ d₂ : G.Dart}, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂

/-- The facial permutation `φ = rot ∘ symm` of a rotation system `R`:
`φ (u → v) = rot (v → u)`, so consecutive darts in a `φ`-orbit satisfy `(φ d).fst = d.snd`. -/
def RotationScheme.facePerm {G : SimpleGraph V} (R : G.RotationScheme) : Equiv.Perm G.Dart :=
  R.rot * dartSymmPerm G

@[simp] lemma RotationScheme.facePerm_apply {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : R.facePerm d = R.rot d.symm := rfl

lemma RotationScheme.fst_facePerm {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : (R.facePerm d).fst = d.snd := R.fst_rot d.symm

@[simp] lemma RotationScheme.fst_rot_symm {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : (R.rot.symm d).fst = d.fst := by
  have h := R.fst_rot (R.rot.symm d)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Global reversal `R.rev` of a rotation system (inverting the cyclic order at every vertex). -/
def RotationScheme.rev {G : SimpleGraph V} (R : G.RotationScheme) : G.RotationScheme where
  rot := R.rot⁻¹
  fst_rot d := R.fst_rot_symm d
  sameCycle_of_fst_eq h := Equiv.Perm.sameCycle_inv.mpr (R.sameCycle_of_fst_eq h)

@[simp] lemma RotationScheme.rev_rot {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.rot = R.rot⁻¹ := rfl

@[simp] lemma RotationScheme.rev_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.rev = R := by
  apply RotationScheme.ext
  exact inv_inv R.rot

/-- Graph isomorphism induced by equality of graphs on the same vertex type. -/
def isoOfEq {G H : SimpleGraph V} (h : G = H) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := by subst h; simp

/-- Dart equivalence induced by a graph isomorphism. -/
def Iso.dartEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
  left_inv d := Dart.ext _ _ (by simp)
  right_inv d := Dart.ext _ _ (by simp)

@[simp] lemma Iso.dartEquiv_fst {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (e.dartEquiv d).fst = e d.fst := rfl

@[simp] lemma Iso.dartEquiv_snd {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (e.dartEquiv d).snd = e d.snd := rfl

@[simp] lemma Iso.dartEquiv_symm_dart {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (d : G.Dart) : (e.dartEquiv d).symm = e.dartEquiv d.symm := rfl

/-- Pushforward of a rotation system along a graph isomorphism. -/
def Iso.mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : H.RotationScheme where
  rot := e.dartEquiv.permCongr R.rot
  fst_rot d := by
    simp only [Equiv.permCongr_apply, Iso.dartEquiv_fst, R.fst_rot]
    exact e.apply_symm_apply d.fst
  sameCycle_of_fst_eq {d₁ d₂} h := by
    have h1 : (e.dartEquiv.symm d₁).fst = (e.dartEquiv.symm d₂).fst := by
      change e.symm d₁.fst = e.symm d₂.fst; rw [h]
    obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq h1
    refine ⟨k, ?_⟩
    have hpow : (e.dartEquiv.permCongr R.rot) ^ k = e.dartEquiv.permCongr (R.rot ^ k) :=
      (map_zpow (Equiv.permCongrHom e.dartEquiv) R.rot k).symm
    rw [hpow]; simp [Equiv.permCongr_apply, hk]

/-- Face permutation commutes with `Iso.mapRotationScheme`. -/
lemma Iso.facePerm_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) :
    (e.mapRotationScheme R).facePerm = e.dartEquiv.permCongr R.facePerm := by
  apply Equiv.ext; intro d
  simp only [RotationScheme.facePerm_apply, Iso.mapRotationScheme, Equiv.permCongr_apply]
  have hs : e.dartEquiv.symm d.symm = (e.dartEquiv.symm d).symm := rfl
  rw [hs]

/-- Equivalence between darts of `G.deleteEdges {e}` and darts of `G` with `d.edge ≠ e`. -/
def deleteEdgeDartEquiv (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).Dart ≃ {d : G.Dart // d.edge ≠ e} where
  toFun d := ⟨⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩, (deleteEdges_adj.mp d.adj).2⟩
  invFun d := ⟨d.1.toProd, deleteEdges_adj.mpr ⟨d.1.adj, d.2⟩⟩
  left_inv _ := Dart.ext _ _ rfl
  right_inv _ := Subtype.ext (Dart.ext _ _ rfl)

@[simp] lemma deleteEdgeDartEquiv_fst (G : SimpleGraph V) (e : Sym2 V)
    (d : (G.deleteEdges {e}).Dart) : (deleteEdgeDartEquiv G e d).1.fst = d.fst := rfl

@[simp] lemma deleteEdgeDartEquiv_snd (G : SimpleGraph V) (e : Sym2 V)
    (d : (G.deleteEdges {e}).Dart) : (deleteEdgeDartEquiv G e d).1.snd = d.snd := rfl

/-- Removing a single element `x` from a permutation orbit `f` via `Equiv.swap x (f x) * f` fixes
`x` and preserves transitivity on the rest of `x`'s orbit (as well as every other orbit). -/
private lemma swap_apply_mul_orbit {α : Type*} [DecidableEq α]
    (f : Equiv.Perm α) (x : α) :
    let f₁ := Equiv.swap x (f x) * f
    f₁ x = x ∧
    (∀ y, y ≠ x → f₁ y ≠ x) ∧
    (∀ y, f y ≠ x → y ≠ x → f₁ y = f y) ∧
    (∀ y z, y ≠ x → z ≠ x → f.SameCycle y z → f₁.SameCycle y z) := by
  intro f₁
  have hfix : f₁ x = x := by
    change Equiv.swap x (f x) (f x) = x; exact Equiv.swap_apply_right x (f x)
  have hne_x : ∀ y, y ≠ x → f₁ y ≠ x := fun y hy h ↦ hy (f₁.injective (h.trans hfix.symm))
  have hagree : ∀ y, f y ≠ x → y ≠ x → f₁ y = f y := by
    intro y hfy hy
    change Equiv.swap x (f x) (f y) = f y
    exact Equiv.swap_apply_of_ne_of_ne hfy (fun h ↦ hy (f.injective h))
  have hstep : ∀ y, y ≠ x → f y ≠ x → f₁.SameCycle y (f y) := by
    intro y hy hfy
    exact ⟨1, by simpa using hagree y hfy hy⟩
  have hjump : f x ≠ x → f₁.SameCycle (f⁻¹ x) (f x) := by
    intro hfx
    refine ⟨1, ?_⟩
    change Equiv.swap x (f x) (f (f.symm x)) = f x
    rw [f.apply_symm_apply, Equiv.swap_apply_left]
  refine ⟨hfix, hne_x, hagree, fun y z hy hz hyz ↦ ?_⟩
  have hnat_sc : ∀ k : ℕ, ∀ u, u ≠ x → (f ^ k) u ≠ x → f₁.SameCycle u ((f ^ k) u) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u hu hfk
      cases k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ m =>
        by_cases hprev : (f ^ m) u = x
        · have hfx : f x ≠ x := fun h ↦ hfk (by rw [pow_succ', Equiv.Perm.mul_apply, hprev, h])
          cases m with
          | zero => exact (hu hprev).elim
          | succ m' =>
            have hm' : (f ^ m') u ≠ x := fun h ↦ by
              have hstep' : f ((f ^ m') u) = (f ^ (m' + 1)) u := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              rw [h] at hstep'
              exact hfx (hstep'.trans hprev)
            have hinv : (f ^ m') u = f⁻¹ x := by
              apply f.injective
              change f ((f ^ m') u) = f (f.symm x)
              rw [f.apply_symm_apply]
              have hstep' : f ((f ^ m') u) = (f ^ (m' + 1)) u := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              rw [hstep']; exact hprev
            have h1 := ih m' (by omega) u hu hm'
            have h2 : f₁.SameCycle ((f ^ m') u) (f x) := hinv ▸ hjump hfx
            have h3 : (f ^ (m' + 1 + 1)) u = f x := by
              rw [pow_succ', Equiv.Perm.mul_apply, hprev]
            exact h3 ▸ h1.trans h2
        · have hstep' : f ((f ^ m) u) = (f ^ (m + 1)) u := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep' ▸ (ih m (by omega) u hu hprev).trans (hstep _ hprev (hstep'.symm ▸ hfk))
  rcases hyz with ⟨k, rfl⟩
  cases k with
  | ofNat n => exact hnat_sc n y hy hz
  | negSucc n =>
    have hpos : (f ^ (n + 1)) ((f ^ Int.negSucc n) y) = y := by
      change (f ^ ((n + 1 : ℕ) : ℤ)) ((f ^ (-(n + 1 : ℤ))) y) = y
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
    have hsc := (hnat_sc (n + 1) ((f ^ Int.negSucc n) y) hz (hpos.symm ▸ hy)).symm
    rwa [hpos] at hsc

/-- Raw ambient rotation permutation obtained from `R` by detaching dart `d₁` and `d₁.symm`. -/
noncomputable def deleteEdgeAmbientRot [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) : Equiv.Perm G.Dart :=
  Equiv.swap d₁.symm (R.rot d₁.symm) * (Equiv.swap d₁ (R.rot d₁) * R.rot)

lemma deleteEdgeAmbientRot_props [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    let r₂ := deleteEdgeAmbientRot R d₁
    r₂ d₁ = d₁ ∧ r₂ d₁.symm = d₁.symm ∧
    (∀ d : G.Dart, (r₂ d).fst = d.fst) ∧
    (∀ d : G.Dart, (r₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge) ∧
    (∀ {x y : G.Dart}, x.edge ≠ d₁.edge → y.edge ≠ d₁.edge → x.fst = y.fst →
      r₂.SameCycle x y) := by
  intro r₂
  let r₁ := Equiv.swap d₁ (R.rot d₁) * R.rot
  have h1 := swap_apply_mul_orbit R.rot d₁
  have h2 := swap_apply_mul_orbit r₁ d₁.symm
  have hne_symm : d₁.symm ≠ d₁ := d₁.symm_ne
  have hfst_ne : d₁.symm.fst ≠ d₁.fst := d₁.snd_ne_fst
  have hr₁_symm : r₁ d₁.symm = R.rot d₁.symm := by
    apply h1.2.2.1 d₁.symm
    · intro h; exact hfst_ne ((R.fst_rot d₁.symm).symm.trans (congrArg (fun d : G.Dart ↦ d.fst) h))
    · exact hne_symm
  have hr₂_eq : r₂ = Equiv.swap d₁.symm (r₁ d₁.symm) * r₁ := by
    simp only [r₂, deleteEdgeAmbientRot, r₁, hr₁_symm]
  have hr₂_d₁ : r₂ d₁ = d₁ := by
    rw [hr₂_eq]
    have hne1 : r₁ d₁ ≠ d₁.symm := by rw [h1.1]; exact hne_symm.symm
    have := h2.2.2.1 d₁ hne1 hne_symm.symm
    rw [this, h1.1]
  have hr₂_d₂ : r₂ d₁.symm = d₁.symm := by
    rw [hr₂_eq]; exact h2.1
  have hfst_r₁ : ∀ d : G.Dart, (r₁ d).fst = d.fst := by
    intro d
    change (Equiv.swap d₁ (R.rot d₁) (R.rot d)).fst = d.fst
    by_cases h : R.rot d = d₁
    · rw [h, Equiv.swap_apply_left]
      exact (R.fst_rot d₁).trans ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (R.fst_rot d))
    · by_cases h' : R.rot d = R.rot d₁
      · rw [h', Equiv.swap_apply_right]
        exact (R.fst_rot d₁).symm.trans
          ((congrArg (fun x : G.Dart ↦ x.fst) h').symm.trans (R.fst_rot d))
      · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact R.fst_rot d
  have hfst_r₂ : ∀ d : G.Dart, (r₂ d).fst = d.fst := by
    intro d; rw [hr₂_eq]
    change (Equiv.swap d₁.symm (r₁ d₁.symm) (r₁ d)).fst = d.fst
    by_cases h : r₁ d = d₁.symm
    · rw [h, Equiv.swap_apply_left]
      exact (hfst_r₁ d₁.symm).trans
        ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (hfst_r₁ d))
    · by_cases h' : r₁ d = r₁ d₁.symm
      · rw [h', Equiv.swap_apply_right]
        exact (hfst_r₁ d₁.symm).symm.trans
          ((congrArg (fun x : G.Dart ↦ x.fst) h').symm.trans (hfst_r₁ d))
      · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hfst_r₁ d
  have hpres : ∀ d : G.Dart, (r₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := by
    intro d
    simp only [ne_eq, dart_edge_eq_iff, not_or]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ ha (h ▸ hr₂_d₁), fun h ↦ hb (h ▸ hr₂_d₂)⟩,
      fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ ha (r₂.injective (h.trans hr₂_d₁.symm)),
        fun h ↦ hb (r₂.injective (h.trans hr₂_d₂.symm))⟩⟩
  refine ⟨hr₂_d₁, hr₂_d₂, hfst_r₂, hpres, fun {x y} hx hy hfst ↦ ?_⟩
  have hx' : x ≠ d₁ ∧ x ≠ d₁.symm := not_or.mp (mt (dart_edge_eq_iff x d₁).mpr hx)
  have hy' : y ≠ d₁ ∧ y ≠ d₁.symm := not_or.mp (mt (dart_edge_eq_iff y d₁).mpr hy)
  have hsc₁ : r₁.SameCycle x y := h1.2.2.2 x y hx'.1 hy'.1 (R.sameCycle_of_fst_eq hfst)
  rw [hr₂_eq]
  exact h2.2.2.2 x y hx'.2 hy'.2 hsc₁

/-- Rotation system induced on `G.deleteEdges {d₁.edge}` by detaching the dart `d₁` and `d₁.symm`.
-/
noncomputable def RotationScheme.deleteEdgeDart {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) : (G.deleteEdges {d₁.edge}).RotationScheme := by
  classical
  let hP := deleteEdgeAmbientRot_props R d₁
  let subPerm : Equiv.Perm {d : G.Dart // d.edge ≠ d₁.edge} :=
    (deleteEdgeAmbientRot R d₁).subtypePerm hP.2.2.2.1
  let e := deleteEdgeDartEquiv G d₁.edge
  refine ⟨e.symm.permCongr subPerm, fun d ↦ ?_, fun {x y} hfst ↦ ?_⟩
  · change (deleteEdgeAmbientRot R d₁ (e d).1).fst = d.fst
    exact hP.2.2.1 (e d).1
  · have hsc := hP.2.2.2.2 (e x).2 (e y).2 hfst
    have hscSub : subPerm.SameCycle (e x) (e y) := Equiv.Perm.sameCycle_subtypePerm.mpr hsc
    obtain ⟨k, hk⟩ := hscSub
    refine ⟨k, ?_⟩
    have hpow : (e.symm.permCongr subPerm) ^ k = e.symm.permCongr (subPerm ^ k) :=
      (map_zpow (Equiv.permCongrHom e.symm) subPerm k).symm
    rw [hpow]; simp [Equiv.permCongr_apply, hk]

/-- Rotation system induced on `G.deleteEdges {e}` for an arbitrary pair `e : Sym2 V`. -/
noncomputable def RotationScheme.deleteEdge {G : SimpleGraph V}
    (R : G.RotationScheme) (e : Sym2 V) : (G.deleteEdges {e}).RotationScheme := by
  classical
  by_cases he : ∃ d : G.Dart, d.edge = e
  · let d₁ := he.choose
    have hd₁ : d₁.edge = e := he.choose_spec
    exact (isoOfEq (by rw [hd₁])).mapRotationScheme (R.deleteEdgeDart d₁)
  · have hEq : G = G.deleteEdges {e} := by
      ext u v; simp only [deleteEdges_adj, Set.mem_singleton_iff, iff_self_and]
      intro hadj hse; exact he ⟨⟨(u, v), hadj⟩, hse⟩
    exact (isoOfEq hEq).mapRotationScheme R

/-- Face permutation of `R.deleteEdgeDart d₁` matches the restriction of the ambient face
permutation `swap d₁.symm (R.rot d₁.symm) * swap d₁ (R.rot d₁) * R.facePerm`. -/
lemma RotationScheme.facePerm_deleteEdgeDart_eq [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    let φ₂ : Equiv.Perm G.Dart :=
      Equiv.swap d₁.symm (R.rot d₁.symm) * (Equiv.swap d₁ (R.rot d₁) * R.facePerm)
    (∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge) ∧
    φ₂ d₁ = d₁.symm ∧ φ₂ d₁.symm = d₁ ∧
    (R.deleteEdgeDart d₁).facePerm =
      (deleteEdgeDartEquiv G d₁.edge).symm.permCongr
        (φ₂.subtypePerm (by
          intro d
          have hP := deleteEdgeAmbientRot_props R d₁
          have hφ₂ : φ₂ = deleteEdgeAmbientRot R d₁ * dartSymmPerm G := by
            simp only [φ₂, deleteEdgeAmbientRot, RotationScheme.facePerm, mul_assoc]
          rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, hP.2.2.2.1, Dart.edge_symm])) := by
  intro φ₂
  have hP := deleteEdgeAmbientRot_props R d₁
  have hφ₂ : φ₂ = deleteEdgeAmbientRot R d₁ * dartSymmPerm G := by
    simp only [φ₂, deleteEdgeAmbientRot, RotationScheme.facePerm, mul_assoc]
  have hpres : ∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := fun d ↦ by
    rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, hP.2.2.2.1, Dart.edge_symm]
  refine ⟨hpres, ?_, ?_, ?_⟩
  · rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply]; exact hP.2.1
  · rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]; exact hP.1
  · apply Equiv.ext; intro d
    simp only [RotationScheme.facePerm_apply, RotationScheme.deleteEdgeDart, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.Perm.subtypePerm_apply]
    apply Dart.ext
    change (@deleteEdgeAmbientRot V (Classical.decEq V) G R d₁
        (deleteEdgeDartEquiv G d₁.edge d.symm).1).toProd =
      (φ₂ (deleteEdgeDartEquiv G d₁.edge d).1).toProd
    rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply]
    have hdec : @deleteEdgeAmbientRot V (Classical.decEq V) G R d₁ =
        deleteEdgeAmbientRot R d₁ := by
      congr 1; exact Subsingleton.elim _ _
    rw [hdec]
    rfl

end RotationSchemeDefs

/-! ### 3. Finite Euler Characteristic and Edge-Deletion Identities -/

section EulerCharacteristic

variable {V W : Type*}

/-- Number of isolated vertices (degree `0`) of `G`. -/
noncomputable def isoCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // ∀ w, ¬ G.Adj v w}

/-- Number of connected components of `G`. -/
noncomputable def compCount (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- Total face count of `(G, R)`: number of `facePerm`-orbits plus isolated vertices. -/
noncomputable def RotationScheme.faceCount {G : SimpleGraph V} (R : G.RotationScheme) : ℕ :=
  permOrbitCount R.facePerm + isoCount G

/-- Euler characteristic `χ(G, R) = |V| - |E| + F(G, R)` of a rotation system on a finite graph. -/
noncomputable def RotationScheme.eulerChar {G : SimpleGraph V} (R : G.RotationScheme) : ℤ :=
  (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ)

/-- A rotation system `R` on a finite graph `G` is a *genus-0 planar map* (`R.IsPlanarMap`) if
`χ(G, R) = 2 * compCount G`. -/
def RotationScheme.IsPlanarMap {G : SimpleGraph V} (R : G.RotationScheme) : Prop :=
  R.eulerChar = 2 * (compCount G : ℤ)

lemma isPlanarMap_iff {G : SimpleGraph V} (R : G.RotationScheme) :
    R.IsPlanarMap ↔ R.eulerChar = 2 * (compCount G : ℤ) := Iff.rfl

/-- Graph isomorphism invariance of `isoCount`, `compCount`, `faceCount`, `eulerChar`, and
`RotationScheme.IsPlanarMap`. -/
theorem Iso.isoCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    isoCount G = isoCount H := by
  unfold isoCount
  refine Nat.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, fun w h ↦ hv (e.symm w) (by
        have := e.symm.map_adj_iff.mpr h; rwa [e.symm_apply_apply] at this)⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun v h ↦ hw (e v) (by
        have := e.map_adj_iff.mpr h; rwa [e.apply_symm_apply] at this)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }

theorem Iso.compCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    compCount G = compCount H := by
  unfold compCount
  refine Nat.card_congr
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun c ↦ by
        refine ConnectedComponent.ind (fun v ↦ ?_) c
        simp [ConnectedComponent.map_mk]
      right_inv := fun c ↦ by
        refine ConnectedComponent.ind (fun v ↦ ?_) c
        simp [ConnectedComponent.map_mk] }

theorem Iso.faceCount_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : (e.mapRotationScheme R).faceCount = R.faceCount := by
  unfold RotationScheme.faceCount
  rw [e.facePerm_mapRotationScheme, permOrbitCount_congr, e.isoCount_eq]

theorem Iso.eulerChar_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : (e.mapRotationScheme R).eulerChar = R.eulerChar := by
  unfold RotationScheme.eulerChar
  have hV : Nat.card W = Nat.card V := Nat.card_congr e.toEquiv.symm
  have hE : Nat.card H.edgeSet = Nat.card G.edgeSet := by
    refine Nat.card_congr
      { toFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map e.symm s, by
          induction s using Sym2.ind with | _ x y => exact e.symm.map_adj_iff.mpr hs⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map e s, by
          induction s using Sym2.ind with | _ x y => exact e.map_adj_iff.mpr hs⟩
        left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
          induction s using Sym2.ind with | _ x y => simp)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
          induction s using Sym2.ind with | _ x y => simp) }
  rw [hV, hE, e.faceCount_mapRotationScheme]

theorem Iso.isPlanarMap_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {R : G.RotationScheme} : (e.mapRotationScheme R).IsPlanarMap ↔ R.IsPlanarMap := by
  simp only [isPlanarMap_iff, e.eulerChar_mapRotationScheme, e.compCount_eq]

/-- Reversing a rotation system preserves `faceCount`, `eulerChar`, and
`RotationScheme.IsPlanarMap`. -/
theorem RotationScheme.faceCount_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.faceCount = R.faceCount := by
  unfold RotationScheme.faceCount
  congr 1
  have hconj : R.rev.facePerm = (dartSymmPerm G).permCongr R.facePerm⁻¹ := by
    apply Equiv.ext; intro d
    simp only [RotationScheme.facePerm, RotationScheme.rev_rot, Equiv.permCongr_apply,
      Equiv.Perm.mul_apply, dartSymmPerm_apply, dartSymmPerm_symm, mul_inv_rev]
    have hinv : (dartSymmPerm G)⁻¹ = dartSymmPerm G := rfl
    rw [hinv]; rfl
  rw [hconj, permOrbitCount_congr]
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quotient.map' id fun _ _ h ↦ Equiv.Perm.sameCycle_inv.mp h) ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    exact Quotient.inductionOn₂ q₁ q₂
      (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_inv.mpr (Quotient.exact h))) hq
  · intro q; exact Quotient.inductionOn q fun x ↦ ⟨⟦x⟧, rfl⟩

theorem RotationScheme.isPlanarMap_rev {G : SimpleGraph V} {R : G.RotationScheme} :
    R.rev.IsPlanarMap ↔ R.IsPlanarMap := by
  simp only [isPlanarMap_iff, RotationScheme.eulerChar, R.faceCount_rev]

/-- On the empty graph `⊥`, every rotation system has `χ = 2 |V| = 2 c(⊥)` and is planar. -/
theorem isPlanarMap_bot (R : (⊥ : SimpleGraph V).RotationScheme) :
    R.IsPlanarMap := by
  classical
  have hD : IsEmpty (⊥ : SimpleGraph V).Dart := ⟨fun d ↦ d.adj⟩
  have hE : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e ↦ by
    obtain ⟨s, hs⟩ := e
    induction s using Sym2.ind with | _ x y => exact hs⟩
  have hOrb : permOrbitCount R.facePerm = 0 := by
    unfold permOrbitCount
    have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)) :=
      ⟨fun q ↦ Quotient.inductionOn q hD.false⟩
    exact Nat.card_of_isEmpty
  have hIso : isoCount (⊥ : SimpleGraph V) = Nat.card V :=
    Nat.card_congr ⟨Subtype.val, fun v ↦ ⟨v, fun _ h ↦ h⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hComp : compCount (⊥ : SimpleGraph V) = Nat.card V := by
    unfold compCount
    refine (Nat.card_congr (Equiv.ofBijective (fun v ↦ (⊥ : SimpleGraph V).connectedComponentMk v)
      ⟨?_, ?_⟩)).symm
    · intro u v h
      obtain ⟨p⟩ := ConnectedComponent.exact h
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    · intro c; exact ConnectedComponent.ind (fun v ↦ ⟨v, rfl⟩) c
  have hE0 : Nat.card (⊥ : SimpleGraph V).edgeSet = 0 := Nat.card_of_isEmpty
  rw [isPlanarMap_iff, RotationScheme.eulerChar, RotationScheme.faceCount, hOrb, zero_add, hIso,
    hComp, hE0]
  omega

/-- Exact change in `isoCount` when deleting an edge `d₁.edge`: increases by `1` for each endpoint
whose degree in `G` was `1` (equivalently `R.rot d₁ = d₁` or `R.rot d₁.symm = d₁.symm`). -/
private lemma isoCount_deleteEdgeDart [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    isoCount (G.deleteEdges {d₁.edge}) =
      isoCount G + (if R.rot d₁ = d₁ then 1 else 0) +
        (if R.rot d₁.symm = d₁.symm then 1 else 0) := by
  classical
  have hiso_iff : ∀ v : V, (∀ w, ¬ (G.deleteEdges {d₁.edge}).Adj v w) ↔
      (∀ w, ¬ G.Adj v w) ∨ (v = d₁.fst ∧ R.rot d₁ = d₁) ∨
        (v = d₁.snd ∧ R.rot d₁.symm = d₁.symm) := by
    intro v; constructor
    · intro hv
      by_cases hG : ∀ w, ¬ G.Adj v w
      · exact Or.inl hG
      · push Not at hG; obtain ⟨w, hvw⟩ := hG
        have hse : s(v, w) = d₁.edge := by
          by_contra hne; exact hv w (deleteEdges_adj.mpr ⟨hvw, hne⟩)
        have hmem : v = d₁.fst ∨ v = d₁.snd := by
          rcases Sym2.eq_iff.mp hse with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hmem with rfl | rfl
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          have hwd : (R.rot d₁).snd = d₁.snd := by
            by_contra hne
            have hse' : s(d₁.fst, (R.rot d₁).snd) ≠ d₁.edge := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hne h2
              · exact d₁.fst_ne_snd h1
            exact hv (R.rot d₁).snd
              (deleteEdges_adj.mpr ⟨(R.fst_rot d₁) ▸ (R.rot d₁).adj, hse'⟩)
          exact Dart.ext _ _ (Prod.ext (R.fst_rot d₁) hwd)
        · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
          have hwd : (R.rot d₁.symm).snd = d₁.fst := by
            by_contra hne
            have hse' : s(d₁.snd, (R.rot d₁.symm).snd) ≠ d₁.edge := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact d₁.snd_ne_fst h1
              · exact hne h2
            have hadj : G.Adj d₁.snd (R.rot d₁.symm).snd := by
              have hfst : (R.rot d₁.symm).fst = d₁.snd := R.fst_rot d₁.symm
              rw [← hfst]; exact (R.rot d₁.symm).adj
            exact hv (R.rot d₁.symm).snd (deleteEdges_adj.mpr ⟨hadj, hse'⟩)
          exact Dart.ext _ _ (Prod.ext (R.fst_rot d₁.symm) hwd)
    · rintro (hG | ⟨rfl, hfix⟩ | ⟨rfl, hfix⟩) w hdel
      · exact hG w (deleteEdges_adj.mp hdel).1
      · obtain ⟨hvw, hne⟩ := deleteEdges_adj.mp hdel
        have hsc := R.sameCycle_of_fst_eq (d₁ := d₁) (d₂ := ⟨(d₁.fst, w), hvw⟩) rfl
        have heq := hsc.eq_of_left hfix
        exact hne (congrArg Dart.edge heq.symm)
      · obtain ⟨hvw, hne⟩ := deleteEdges_adj.mp hdel
        have hsc := R.sameCycle_of_fst_eq (d₁ := d₁.symm) (d₂ := ⟨(d₁.snd, w), hvw⟩) rfl
        have heq := hsc.eq_of_left hfix
        exact hne ((congrArg Dart.edge heq.symm).trans d₁.edge_symm)
  let S0 : Set V := {v | ∀ w, ¬ G.Adj v w}
  let S1 : Set V := {v | v = d₁.fst ∧ R.rot d₁ = d₁}
  let S2 : Set V := {v | v = d₁.snd ∧ R.rot d₁.symm = d₁.symm}
  have hU : {v : V | ∀ w, ¬ (G.deleteEdges {d₁.edge}).Adj v w} = (S0 ∪ S1) ∪ S2 := by
    ext v; simp only [S0, S1, S2, Set.mem_union, Set.mem_ofPred_eq, hiso_iff]; tauto
  have hdisj01 : Disjoint S0 S1 :=
    Set.disjoint_left.mpr fun v hv0 hv1 ↦ hv0 d₁.snd (hv1.1.symm ▸ d₁.adj)
  have hdisj012 : Disjoint (S0 ∪ S1) S2 :=
    Set.disjoint_left.mpr fun v hv hv2 ↦
      hv.elim (fun h0 ↦ h0 d₁.fst (hv2.1.symm ▸ d₁.adj.symm))
        (fun h1 ↦ d₁.snd_ne_fst (hv2.1.symm.trans h1.1))
  have hfin0 : S0.Finite := Set.toFinite _
  have hfin1 : S1.Finite := Set.toFinite _
  have hfin2 : S2.Finite := Set.toFinite _
  have hc1 : S1.ncard = if R.rot d₁ = d₁ then 1 else 0 := by
    by_cases h : R.rot d₁ = d₁
    · have hS1 : S1 = {d₁.fst} := by ext v; simp [S1, h]
      simp [hS1, h]
    · have hS1 : S1 = ∅ := by ext v; simp [S1, h]
      simp [hS1, h]
  have hc2 : S2.ncard = if R.rot d₁.symm = d₁.symm then 1 else 0 := by
    by_cases h : R.rot d₁.symm = d₁.symm
    · have hS2 : S2 = {d₁.snd} := by ext v; simp [S2, h]
      simp [hS2, h]
    · have hS2 : S2 = ∅ := by ext v; simp [S2, h]
      simp [hS2, h]
  have hcard_eq : ∀ P : V → Prop, Nat.card {v : V // P v} = ({v : V | P v} : Set V).ncard :=
    fun _ ↦ (Set.ncard_def _).symm
  unfold isoCount
  rw [hcard_eq, hcard_eq, hU, Set.ncard_union_eq hdisj012 (hfin0.union hfin1) hfin2,
    Set.ncard_union_eq hdisj01 hfin0 hfin1, hc1, hc2]

/-- Exact face-count change when deleting an edge `d₁.edge` from `(G, R)`:
deleting an edge whose two darts lie in the same face increases `faceCount` by `1`;
deleting an edge whose two darts lie in distinct faces decreases `faceCount` by `1`. -/
theorem RotationScheme.faceCount_deleteEdgeDart [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    (R.facePerm.SameCycle d₁ d₁.symm → (R.deleteEdgeDart d₁).faceCount = R.faceCount + 1) ∧
    (¬ R.facePerm.SameCycle d₁ d₁.symm → (R.deleteEdgeDart d₁).faceCount + 1 = R.faceCount) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let φ := R.facePerm
  let φ₁ := Equiv.swap d₁ (R.rot d₁) * φ
  let φ₂ := Equiv.swap d₁.symm (R.rot d₁.symm) * φ₁
  have hF := R.facePerm_deleteEdgeDart_eq d₁
  have hS : ∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := hF.1
  have hS_eq : {d : G.Dart | d.edge ≠ d₁.edge} = ({d₁, d₁.symm} : Set G.Dart)ᶜ := by
    ext d; simp [dart_edge_eq_iff, not_or]
  have horb₂ : permOrbitCount φ₂ = permOrbitCount (R.deleteEdgeDart d₁).facePerm + 1 := by
    rw [hF.2.2.2, permOrbitCount_congr]
    exact permOrbitCount_add_twoCycle φ₂ hS hF.2.1 hF.2.2.1 hS_eq
  have hφd₂ : φ d₁.symm = R.rot d₁ := by
    simp [φ, RotationScheme.facePerm_apply]
  have hφd₁ : φ d₁ = R.rot d₁.symm := rfl
  have hφ₁_d₂ : φ₁ d₁.symm = d₁ := by
    change Equiv.swap d₁ (R.rot d₁) (φ d₁.symm) = d₁
    rw [hφd₂, Equiv.swap_apply_right]
  have hφ₁_d₁ : φ₁ d₁ = R.rot d₁.symm := by
    change Equiv.swap d₁ (R.rot d₁) (φ d₁) = R.rot d₁.symm
    rw [hφd₁]
    have h1 : R.rot d₁.symm ≠ d₁ := fun h ↦
      d₁.snd_ne_fst ((R.fst_rot d₁.symm).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h))
    have h2 : R.rot d₁.symm ≠ R.rot d₁ := fun h ↦
      d₁.snd_ne_fst ((R.fst_rot d₁.symm).symm.trans
        ((congrArg (fun x : G.Dart ↦ x.fst) h).trans (R.fst_rot d₁)))
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hstep2 : permOrbitCount φ₂ + (if R.rot d₁.symm = d₁.symm then 1 else 0) =
      permOrbitCount φ₁ + 1 := by
    by_cases h2 : R.rot d₁.symm = d₁.symm
    · have hsw : Equiv.swap d₁.symm (R.rot d₁.symm) = 1 := by rw [h2, Equiv.swap_self]; rfl
      have hφ₂_eq : φ₂ = φ₁ := by simp only [φ₂, hsw, one_mul]
      simp [h2, hφ₂_eq]
    · have hsc2 : φ₁.SameCycle d₁.symm (R.rot d₁.symm) :=
        ⟨2, by change φ₁ (φ₁ d₁.symm) = R.rot d₁.symm; rw [hφ₁_d₂, hφ₁_d₁]⟩
      have hc := permOrbitCount_swap_mul_of_sameCycle (Ne.symm h2) hsc2
      simp only [h2, ↓reduceIte, add_zero]
      exact hc
  have hiso := isoCount_deleteEdgeDart R d₁
  have hsc_rot : φ.SameCycle d₁ (R.rot d₁) ↔ φ.SameCycle d₁ d₁.symm := by
    rw [← hφd₂, Equiv.Perm.sameCycle_apply_right]
  constructor
  · intro hsc
    have hstep1 : permOrbitCount φ₁ + (if R.rot d₁ = d₁ then 1 else 0) = permOrbitCount φ + 1 := by
      by_cases h1 : R.rot d₁ = d₁
      · have hsw : Equiv.swap d₁ (R.rot d₁) = 1 := by rw [h1, Equiv.swap_self]; rfl
        have hφ₁_eq : φ₁ = φ := by simp only [φ₁, hsw, one_mul]
        simp [h1, hφ₁_eq]
      · have hc := permOrbitCount_swap_mul_of_sameCycle (Ne.symm h1) (hsc_rot.mpr hsc)
        simp only [h1, ↓reduceIte, add_zero]
        exact hc
    unfold RotationScheme.faceCount
    dsimp only [φ] at hstep1
    omega
  · intro hnot
    have h1 : R.rot d₁ ≠ d₁ := fun h ↦ hnot (by
      have hφ_eq : φ d₁.symm = d₁ := hφd₂.trans h
      exact Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hφ_eq⟩)
    have hstep1 : permOrbitCount φ₁ + 1 = permOrbitCount φ :=
      (permOrbitCount_swap_mul_of_not_sameCycle (mt hsc_rot.mp hnot)).1
    unfold RotationScheme.faceCount
    dsimp only [φ] at hstep1
    simp only [h1, ↓reduceIte, add_zero] at hiso
    omega

/-- Number of edges decreases by `1` when deleting an existing edge `d₁.edge`. -/
lemma card_edgeSet_deleteEdgeDart [Finite V] {G : SimpleGraph V} (d₁ : G.Dart) :
    Nat.card (G.deleteEdges {d₁.edge}).edgeSet + 1 = Nat.card G.edgeSet := by
  classical
  have hfin : G.edgeSet.Finite := Set.toFinite _
  have hsub : (G.deleteEdges {d₁.edge}).edgeSet = G.edgeSet \ {d₁.edge} := by
    ext e; simp [edgeSet_deleteEdges]
  have hcard : ∀ S : Set (Sym2 V), Nat.card S = S.ncard := fun _ ↦ (Set.ncard_def _).symm
  rw [hcard, hcard, hsub]
  exact Set.ncard_sdiff_singleton_add_one d₁.edge_mem hfin

/-- Exact change in `compCount` when deleting an edge `d₁.edge`:
stays unchanged if `d₁.fst` and `d₁.snd` remain reachable in `G \ {d₁.edge}`, and increases by `1`
otherwise. -/
theorem compCount_deleteEdgeDart [Finite V] {G : SimpleGraph V} (d₁ : G.Dart) :
    ((G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd →
      compCount (G.deleteEdges {d₁.edge}) = compCount G) ∧
    (¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd →
      compCount (G.deleteEdges {d₁.edge}) = compCount G + 1) := by
  classical
  let G' := G.deleteEdges {d₁.edge}
  let ι : G' →g G := Hom.ofLE (deleteEdges_le {d₁.edge})
  let π : G'.ConnectedComponent → G.ConnectedComponent := ConnectedComponent.map ι
  have hsurj : Function.Surjective π := fun c ↦
    ConnectedComponent.ind (fun v ↦ ⟨G'.connectedComponentMk v, rfl⟩) c
  have hwalk_split : ∀ {x y : V} (p : G.Walk x y),
      G'.Reachable x y ∨
      ((G'.Reachable x d₁.fst ∨ G'.Reachable x d₁.snd) ∧
        (G'.Reachable y d₁.fst ∨ G'.Reachable y d₁.snd)) := by
    intro x y p
    induction p with
    | nil => exact Or.inl Reachable.rfl
    | @cons a b c hab rest ih =>
      by_cases he : s(a, b) = d₁.edge
      · have hab_mem : (a = d₁.fst ∧ b = d₁.snd) ∨ (a = d₁.snd ∧ b = d₁.fst) :=
          Sym2.eq_iff.mp he
        have ha : G'.Reachable a d₁.fst ∨ G'.Reachable a d₁.snd :=
          hab_mem.elim (fun h ↦ Or.inl (h.1 ▸ Reachable.rfl))
            (fun h ↦ Or.inr (h.1 ▸ Reachable.rfl))
        have hb : G'.Reachable b d₁.fst ∨ G'.Reachable b d₁.snd :=
          hab_mem.elim (fun h ↦ Or.inr (h.2 ▸ Reachable.rfl))
            (fun h ↦ Or.inl (h.2 ▸ Reachable.rfl))
        rcases ih with hbc | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb.imp (fun h ↦ hbc.symm.trans h) (fun h ↦ hbc.symm.trans h)⟩
        · exact Or.inr ⟨ha, hc⟩
      · have hab' : G'.Adj a b := deleteEdges_adj.mpr ⟨hab, he⟩
        rcases ih with hbc | ⟨hb, hc⟩
        · exact Or.inl (hab'.reachable.trans hbc)
        · exact Or.inr ⟨hb.imp (fun h ↦ hab'.reachable.trans h)
            (fun h ↦ hab'.reachable.trans h), hc⟩
  constructor
  · intro hreach
    have hinj : Function.Injective π := by
      intro c₁ c₂ h
      refine ConnectedComponent.ind (fun x ↦ ConnectedComponent.ind (fun y hxy ↦ ?_) c₂) c₁ h
      obtain ⟨p⟩ := ConnectedComponent.exact hxy
      apply ConnectedComponent.sound
      rcases hwalk_split p with hxy' | ⟨hx, hy⟩
      · exact hxy'
      · rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
        · exact hx1.trans hy1.symm
        · exact hx1.trans (hreach.trans hy2.symm)
        · exact hx2.trans (hreach.symm.trans hy1.symm)
        · exact hx2.trans hy2.symm
    exact Nat.card_congr (Equiv.ofBijective π ⟨hinj, hsurj⟩)
  · intro hnot
    have _ : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk Quot.exists_rep
    have _ : Finite G'.ConnectedComponent :=
      Finite.of_surjective G'.connectedComponentMk Quot.exists_rep
    let c₀ : G.ConnectedComponent := G.connectedComponentMk d₁.fst
    let c₁' : G'.ConnectedComponent := G'.connectedComponentMk d₁.fst
    let c₂' : G'.ConnectedComponent := G'.connectedComponentMk d₁.snd
    have hc₁₂' : c₁' ≠ c₂' := fun h ↦ hnot (ConnectedComponent.exact h)
    have hπ₁ : π c₁' = c₀ := rfl
    have hπ₂ : π c₂' = c₀ := ConnectedComponent.sound d₁.adj.symm.reachable
    let f : G.ConnectedComponent ⊕ Unit → G'.ConnectedComponent := Sum.elim
      (fun c ↦ if c = c₀ then c₁' else (hsurj c).choose) (fun _ ↦ c₂')
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro (a | ⟨⟩) (b | ⟨⟩) h
        · dsimp only [f, Sum.elim_inl] at h
          by_cases ha : a = c₀ <;> by_cases hb : b = c₀
          · exact congrArg Sum.inl (ha.trans hb.symm)
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [hπ₁, (hsurj b).choose_spec] at this
            exact (hb this.symm).elim
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [hπ₁, (hsurj a).choose_spec] at this
            exact (ha this).elim
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj a).choose_spec, (hsurj b).choose_spec] at this
            exact congrArg Sum.inl this
        · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
          by_cases ha : a = c₀
          · simp only [ha, ↓reduceIte] at h; exact (hc₁₂' h).elim
          · simp only [ha, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj a).choose_spec, hπ₂] at this
            exact (ha this).elim
        · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
          by_cases hb : b = c₀
          · simp only [hb, ↓reduceIte] at h; exact (hc₁₂' h.symm).elim
          · simp only [hb, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj b).choose_spec, hπ₂] at this
            exact (hb this.symm).elim
        · rfl
      · intro c'
        by_cases hπc : π c' = c₀
        · refine ConnectedComponent.ind (fun x hx ↦ ?_) c' hπc
          obtain ⟨p⟩ := ConnectedComponent.exact hx
          rcases hwalk_split p with hxd₁ | ⟨hx', _⟩
          · refine ⟨Sum.inl c₀, ?_⟩
            simp only [f, Sum.elim_inl, ↓reduceIte, c₁']
            exact ConnectedComponent.sound hxd₁.symm
          · rcases hx' with hx1 | hx2
            · refine ⟨Sum.inl c₀, ?_⟩
              simp only [f, Sum.elim_inl, ↓reduceIte, c₁']
              exact ConnectedComponent.sound hx1.symm
            · refine ⟨Sum.inr (), ?_⟩
              simp only [f, Sum.elim_inr, c₂']
              exact ConnectedComponent.sound hx2.symm
        · refine ⟨Sum.inl (π c'), ?_⟩
          dsimp only [f, Sum.elim_inl]
          simp only [hπc, ↓reduceIte]
          have hsame : π (hsurj (π c')).choose = π c' := (hsurj (π c')).choose_spec
          revert hπc hsame
          generalize (hsurj (π c')).choose = a'
          refine ConnectedComponent.ind
            (fun x ↦ ConnectedComponent.ind (fun y hnot0 hsame ↦ ?_) c') a'
          obtain ⟨p⟩ := ConnectedComponent.exact hsame
          rcases hwalk_split p with hxy' | ⟨_, hy⟩
          · exact ConnectedComponent.sound hxy'
          · exfalso; apply hnot0
            rcases hy with hy1 | hy2
            · exact ConnectedComponent.sound (hy1.map ι)
            · exact (ConnectedComponent.sound (hy2.map ι)).trans hπ₂
    have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
    rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
    exact hcard.symm

/-- If `d₁.edge` is a bridge of `G` (deleting it disconnects `d₁.fst` from `d₁.snd`), then both
darts `d₁` and `d₁.symm` lie in the same face of any rotation system `R`. -/
theorem RotationScheme.sameCycle_of_not_reachable_deleteEdge [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart)
    (hbr : ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    R.facePerm.SameCycle d₁ d₁.symm := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  by_contra hnot
  have hex : ∃ n : ℕ, 0 < n ∧ (R.facePerm ^ n) d₁ = d₁ :=
    ⟨orderOf R.facePerm, orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩
  let L := Nat.find hex
  obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hex
  have hreach : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      (G.deleteEdges {d₁.edge}).Reachable d₁.snd ((R.facePerm ^ k) d₁).fst := by
    intro k; induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hkL
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [pow_one, R.fst_facePerm]
      · have ih' := ih hkpos (Nat.le_of_succ_le hkL)
        let d := (R.facePerm ^ k) d₁
        have hd_ne₁ : d ≠ d₁ := fun h ↦ Nat.find_min hex (Nat.lt_of_succ_le hkL) ⟨hkpos, h⟩
        have hd_ne₂ : d ≠ d₁.symm := fun h ↦ hnot ⟨(k : ℤ), by simpa [d] using h⟩
        have hedge : d.edge ≠ d₁.edge :=
          mt (dart_edge_eq_iff d d₁).mp (not_or.mpr ⟨hd_ne₁, hd_ne₂⟩)
        have hadj : (G.deleteEdges {d₁.edge}).Adj d.fst d.snd :=
          deleteEdges_adj.mpr ⟨d.adj, hedge⟩
        have hfst : ((R.facePerm ^ (k + 1)) d₁).fst = d.snd := by
          rw [pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm d
        rw [hfst]
        exact ih'.trans hadj.reachable
  have hdone := hreach L hL_pos le_rfl
  rw [hL_eq] at hdone
  exact hbr hdone.symm

end EulerCharacteristic
end SimpleGraph
end Unit46

section Unit47
-- PlaneEuler433.ContractionCore
namespace SimpleGraph
variable {V : Type*}
/-- The quotient simple graph $G / s$ on `Quotient s` obtained by pushing `G` forward along the
quotient projection `Quotient.mk s`. -/
def quotientGraph (G : SimpleGraph V) (s : Setoid V) : SimpleGraph (Quotient s) :=
  G.map (Quotient.mk s)

/-- Definitional expansion of `SimpleGraph.quotientGraph`. -/
lemma quotientGraph_def (G : SimpleGraph V) (s : Setoid V) :
    G.quotientGraph s = G.map (Quotient.mk s) := rfl

/-- Adjacency characterization for `SimpleGraph.quotientGraph`: distinct equivalence classes
`c₁, c₂ : Quotient s` are adjacent in `G.quotientGraph s` if and only if some edge of `G` connects
a representative of `c₁` to a representative of `c₂`. -/
@[simp]
lemma quotientGraph_adj_iff {G : SimpleGraph V} {s : Setoid V} {c₁ c₂ : Quotient s} :
    (G.quotientGraph s).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ Quotient.mk s x = c₁ ∧ Quotient.mk s y = c₂ := Iff.rfl

/-- The equivalence relation $\sim_e$ on `V` identifying the two members of an unordered pair
`e : Sym2 V`, characterized by `x = y ∨ s(x, y) = e`. -/
@[instance_reducible]
def edgeSetoid (e : Sym2 V) : Setoid V where
  r x y := x = y ∨ s(x, y) = e
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun hxy hyz ↦ ?_⟩
    · exact h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (Sym2.eq_swap.trans h)
    · rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact (Sym2.eq_iff.mp (hxy.trans hyz.symm)).elim
            (fun ⟨h, _⟩ ↦ h ▸ Or.inr hyz) fun ⟨h, _⟩ ↦ Or.inl h

/-- Unfolding characterization of the relation `SimpleGraph.edgeSetoid`. -/
@[simp]
lemma edgeSetoid_rel_iff {e : Sym2 V} {x y : V} :
    (edgeSetoid e).r x y ↔ x = y ∨ s(x, y) = e := Iff.rfl

/-- Canonical quotient projection `V → Quotient (edgeSetoid e)` for single-edge contraction along
`e : Sym2 V`. -/
def contractProj (e : Sym2 V) : V → Quotient (edgeSetoid e) := Quotient.mk (edgeSetoid e)

/-- Definitional expansion of `SimpleGraph.contractProj`. -/
lemma contractProj_def (e : Sym2 V) : contractProj e = Quotient.mk (edgeSetoid e) := rfl

/-- Equality characterization for `SimpleGraph.contractProj`: two vertices have the same image under
`contractProj e` if and only if they are equal or form the unordered pair `e`. -/
@[simp]
lemma contractProj_eq_iff {e : Sym2 V} {x y : V} :
    contractProj e x = contractProj e y ↔ x = y ∨ s(x, y) = e := Quotient.eq

/-- The single-edge contraction $G / e$ of a simple graph `G` along an unordered pair
`e : Sym2 V`, defined as the quotient simple graph `G.quotientGraph (edgeSetoid e)`. -/
def contractEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph (Quotient (edgeSetoid e)) :=
  G.quotientGraph (edgeSetoid e)

/-- Definitional expansion of `SimpleGraph.contractEdge`. -/
lemma contractEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.contractEdge e = G.quotientGraph (edgeSetoid e) := rfl

/-- Adjacency characterization for `SimpleGraph.contractEdge`: distinct classes `c₁, c₂` are
adjacent in `G.contractEdge e` if and only if some edge of `G` connects a representative of `c₁` to
a representative of `c₂`. -/
@[simp]
lemma contractEdge_adj_iff {G : SimpleGraph V} {e : Sym2 V} {c₁ c₂ : Quotient (edgeSetoid e)} :
    (G.contractEdge e).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ contractProj e x = c₁ ∧ contractProj e y = c₂ := Iff.rfl


private noncomputable def complSingletonEquivQuotientEdgeSetoid {u v : V} (hne : u ≠ v) :
    ({v}ᶜ : Set V) ≃ Quotient (edgeSetoid s(u, v)) := by
  refine Equiv.ofBijective (fun x ↦ contractProj s(u, v) x.1) ⟨?_, fun c ↦ ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    rcases contractProj_eq_iff.mp hxy with h | h
    · exact h
    · rcases Sym2.eq_iff.mp h with ⟨_, hyv⟩ | ⟨hxv, _⟩
      · exact False.elim (hy hyv)
      · exact False.elim (hx hxv)
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    classical
    by_cases hxv : x = v
    · subst hxv; exact ⟨⟨u, hne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
    · exact ⟨⟨x, hxv⟩, rfl⟩

/-- Contracting an edge `G.Adj u v` on a finite vertex type decreases `Nat.card` by exactly `1`:
`Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card V`. -/
theorem Adj.natCard_quotient_edgeSetoid_add_one [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card V := by
  rw [Nat.card_congr (complSingletonEquivQuotientEdgeSetoid hadj.ne).symm,
    Nat.card_coe_set_eq, Set.ncard_compl]
  have hv : ({v} : Set V).ncard = 1 := Set.ncard_singleton v
  have hle : ({v} : Set V).ncard ≤ Nat.card V := by
    rw [hv, Nat.one_le_iff_ne_zero, Nat.card_ne_zero]; exact ⟨⟨v⟩, inferInstance⟩
  omega

/-- `Fintype.card` version of `SimpleGraph.Adj.natCard_quotient_edgeSetoid_add_one`. -/
theorem Adj.card_quotient_edgeSetoid_add_one [Fintype V] {G : SimpleGraph V} {u v : V}
    [Fintype (Quotient (edgeSetoid s(u, v)))] (hadj : G.Adj u v) :
    Fintype.card (Quotient (edgeSetoid s(u, v))) + 1 = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using hadj.natCard_quotient_edgeSetoid_add_one

/-- Exact common-neighbor edge-count formula under single-edge contraction on a finite vertex type:
for `G.Adj u v`, contracting `s(u, v)` removes `s(u, v)` and merges one edge pair for each common
neighbor `w ∈ G.neighborSet u ∩ G.neighborSet v`. -/
theorem Adj.ncard_edgeSet_eq_ncard_contractEdge_add [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    G.edgeSet.ncard =
      (G.contractEdge s(u, v)).edgeSet.ncard + 1 +
        (G.neighborSet u ∩ G.neighborSet v).ncard := by
  let π := contractProj s(u, v)
  let C : Set V := G.neighborSet u ∩ G.neighborSet v
  let A : Set (Sym2 V) := (fun w ↦ s(v, w)) '' C
  let B : Set (Sym2 V) := (G.edgeSet \ {s(u, v)}) \ A
  have heG : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  have hA_sub : A ⊆ G.edgeSet \ {s(u, v)} := by
    rintro _ ⟨w, ⟨huw, hvw⟩, rfl⟩
    refine ⟨G.mem_edgeSet.mpr hvw, fun h ↦ ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hwu⟩
    · exact hadj.ne hvu.symm
    · exact huw.ne hwu.symm
  have hA_card : A.ncard = C.ncard := by
    refine Set.ncard_image_of_injective C fun w₁ w₂ h ↦ ?_
    rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨hvw₂, hvw₁⟩ <;> [exact hw; exact hvw₁.trans hvw₂]
  have hπ_uv : π u = π v := contractProj_eq_iff.mpr (Or.inr rfl)
  have hbij : Set.BijOn (Sym2.map π) B (G.contractEdge s(u, v)).edgeSet := by
    refine ⟨fun f hf ↦ ?_, ?_, fun g hg ↦ ?_⟩
    · rcases hf with ⟨⟨hfG, hfe⟩, _⟩
      induction f with | h x y =>
        have hxy : G.Adj x y := G.mem_edgeSet.mp hfG
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, contractEdge_adj_iff]
        exact ⟨fun hp ↦ hfe ((contractProj_eq_iff.mp hp).resolve_left hxy.ne), x, y, hxy, rfl, rfl⟩
    · intro f₁ ⟨⟨hf₁G, hf₁e⟩, hf₁A⟩ f₂ ⟨⟨hf₂G, hf₂e⟩, hf₂A⟩ heq
      induction f₁ with | h x₁ y₁ => induction f₂ with | h x₂ y₂ =>
        have hxy₁ : G.Adj x₁ y₁ := G.mem_edgeSet.mp hf₁G
        have hxy₂ : G.Adj x₂ y₂ := G.mem_edgeSet.mp hf₂G
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        have hpair : ∀ {a b c d : V}, G.Adj a b → s(a, b) ≠ s(u, v) → s(a, b) ∉ A →
            G.Adj c d → s(c, d) ≠ s(u, v) → s(c, d) ∉ A →
            π a = π c → π b = π d → s(a, b) = s(c, d) := by
          intro a b c d hab habe habA hcd _ hcdA hac hbd
          rcases contractProj_eq_iff.mp hac with rfl | hac_e
          · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
            · rfl
            · rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hcdA ⟨a, ⟨hab.symm, hcd.symm⟩, Sym2.eq_swap⟩)
              · exact False.elim (habA ⟨a, ⟨hcd.symm, hab.symm⟩, Sym2.eq_swap⟩)
          · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
            · rcases Sym2.eq_iff.mp hac_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hcdA ⟨b, ⟨hab, hcd⟩, rfl⟩)
              · exact False.elim (habA ⟨b, ⟨hcd, hab⟩, rfl⟩)
            · have ha_uv : a = u ∨ a = v := by
                rcases Sym2.eq_iff.mp hac_e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  [exact Or.inl rfl; exact Or.inr rfl]
              have hb_uv : b = u ∨ b = v := by
                rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  [exact Or.inl rfl; exact Or.inr rfl]
              rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
              · exact False.elim (hab.ne rfl)
              · exact False.elim (habe rfl)
              · exact False.elim (habe Sym2.eq_swap)
              · exact False.elim (hab.ne rfl)
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hpair hxy₁ hf₁e hf₁A hxy₂ hf₂e hf₂A hx hy
        · exact (hpair hxy₁ hf₁e hf₁A hxy₂.symm (Sym2.eq_swap.trans_ne hf₂e)
            (fun h ↦ hf₂A (Sym2.eq_swap ▸ h)) hx hy).trans Sym2.eq_swap
    · induction g with | h c₁ c₂ =>
        obtain ⟨hcne, x, y, hxy, rfl, rfl⟩ :=
          contractEdge_adj_iff.mp ((G.contractEdge s(u, v)).mem_edgeSet.mp hg)
        have hxye : s(x, y) ≠ s(u, v) := fun h ↦ hcne (contractProj_eq_iff.mpr (Or.inr h))
        classical
        by_cases hA : s(x, y) ∈ A
        · rcases hA with ⟨w, ⟨huw, hvw⟩, heq⟩
          have huw_ne_e : s(u, w) ≠ s(u, v) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨huv, _⟩ <;>
              [exact hvw.ne rfl; exact hadj.ne huv]
          have huw_not_A : s(u, w) ∉ A := by
            rintro ⟨w', ⟨huw', _⟩, h⟩
            rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hw'u⟩ <;>
              [exact hadj.ne hvu.symm; exact huw'.ne hw'u.symm]
          refine ⟨s(u, w), ⟨⟨G.mem_edgeSet.mpr huw, huw_ne_e⟩, huw_not_A⟩, ?_⟩
          have hmap_vw : Sym2.map π s(u, w) = Sym2.map π s(v, w) := by
            rw [Sym2.map_mk, Sym2.map_mk, hπ_uv]
          exact hmap_vw.trans ((congrArg (Sym2.map π) heq).trans (Sym2.map_mk π x y))
        · exact ⟨s(x, y), ⟨⟨G.mem_edgeSet.mpr hxy, hxye⟩, hA⟩, Sym2.map_mk π x y⟩
  have hB_card : B.ncard = (G.contractEdge s(u, v)).edgeSet.ncard := hbij.ncard_eq
  have hdiff1 : B.ncard + A.ncard = (G.edgeSet \ {s(u, v)}).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hA_sub (Set.toFinite _)
  have hdiff0 : (G.edgeSet \ {s(u, v)}).ncard + 1 = G.edgeSet.ncard := by
    have h :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr heG) (Set.toFinite _)
    rwa [Set.ncard_singleton] at h
  have hCA : A.ncard = (G.neighborSet u ∩ G.neighborSet v).ncard := hA_card
  omega

/-- Contracting an edge `G.Adj u v` on a finite vertex type strictly decreases the edge count:
`(G.contractEdge s(u, v)).edgeSet.ncard + 1 ≤ G.edgeSet.ncard`. -/
theorem Adj.ncard_edgeSet_contractEdge_add_one_le [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    (G.contractEdge s(u, v)).edgeSet.ncard + 1 ≤ G.edgeSet.ncard := by
  have h := hadj.ncard_edgeSet_eq_ncard_contractEdge_add; omega


end SimpleGraph
end Unit47

section Unit48
-- PlaneEuler433.RotationHereditary
namespace SimpleGraph
section EulerCharacteristic
variable {V W : Type*}
theorem RotationScheme.eulerChar_le_and_even [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) :
    R.eulerChar ≤ 2 * (compCount G : ℤ) ∧ Even (2 * (compCount G : ℤ) - R.eulerChar) := by
  classical
  suffices ∀ (n : ℕ) (H : SimpleGraph V) (RH : H.RotationScheme),
      Nat.card H.edgeSet = n →
      RH.eulerChar ≤ 2 * (compCount H : ℤ) ∧ Even (2 * (compCount H : ℤ) - RH.eulerChar) by
    exact this (Nat.card G.edgeSet) G R rfl
  intro n
  induction n with
  | zero =>
    intro H RH hE
    have hbot : H = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      intro hadj
      have hne : (H.edgeSet).Nonempty := ⟨s(u, v), hadj⟩
      have hpos : 0 < Nat.card H.edgeSet := Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
      omega
    subst hbot
    have hp := isPlanarMap_bot RH
    rw [isPlanarMap_iff] at hp
    rw [hp]; exact ⟨le_rfl, by simp⟩
  | succ n ih =>
    intro H RH hE
    have hpos : 0 < Nat.card H.edgeSet := by omega
    obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    induction e using Sym2.ind with
    | _ u v =>
      let d₁ : H.Dart := ⟨(u, v), he⟩
      let H' := H.deleteEdges {d₁.edge}
      let RH' := RH.deleteEdgeDart d₁
      have hE_rel := card_edgeSet_deleteEdgeDart d₁
      have hE' : Nat.card H'.edgeSet = n := by dsimp only [H']; omega
      obtain ⟨hle', hev'⟩ := ih H' RH' hE'
      have hF := RH.faceCount_deleteEdgeDart d₁
      have hC := compCount_deleteEdgeDart d₁
      by_cases hreach : H'.Reachable d₁.fst d₁.snd
      · have hCeq : compCount H' = compCount H := hC.1 hreach
        by_cases hsc : RH.facePerm.SameCycle d₁ d₁.symm
        · have hFeq : RH'.faceCount = RH.faceCount + 1 := hF.1 hsc
          have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
              (2 * (compCount H' : ℤ) - RH'.eulerChar) + 2 := by
            dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
          rw [hdiff]
          exact ⟨by omega, hev'.add ⟨1, by omega⟩⟩
        · have hFeq : RH'.faceCount + 1 = RH.faceCount := hF.2 hsc
          have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
              2 * (compCount H' : ℤ) - RH'.eulerChar := by
            dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
          rw [hdiff]; exact ⟨by omega, hev'⟩
      · have hCeq : compCount H' = compCount H + 1 := hC.2 hreach
        have hsc : RH.facePerm.SameCycle d₁ d₁.symm :=
          RH.sameCycle_of_not_reachable_deleteEdge d₁ hreach
        have hFeq : RH'.faceCount = RH.faceCount + 1 := hF.1 hsc
        have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
            2 * (compCount H' : ℤ) - RH'.eulerChar := by
          dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
        rw [hdiff]; exact ⟨by omega, hev'⟩

/-- In a finite genus-0 planar map, deleting any edge yields a genus-0 planar map, and an edge's
two darts lie in the same face if and only if the edge is a bridge. -/
theorem RotationScheme.IsPlanarMap.deleteEdgeDart [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (d₁ : G.Dart) :
    (R.deleteEdgeDart d₁).IsPlanarMap ∧
      (R.facePerm.SameCycle d₁ d₁.symm ↔ ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) := by
  let G' := G.deleteEdges {d₁.edge}
  let R' := R.deleteEdgeDart d₁
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := R.faceCount_deleteEdgeDart d₁
  have hC := compCount_deleteEdgeDart d₁
  have hle' := R'.eulerChar_le_and_even.1
  rw [isPlanarMap_iff] at hP ⊢
  by_cases hreach : G'.Reachable d₁.fst d₁.snd
  · have hCeq := hC.1 hreach
    have hnot : ¬ R.facePerm.SameCycle d₁ d₁.symm := by
      intro hsc
      have hFeq := hF.1 hsc
      dsimp only [G', R', RotationScheme.eulerChar] at hP hle' hE hCeq hFeq
      omega
    have hFeq := hF.2 hnot
    refine ⟨?_, ⟨fun h ↦ (hnot h).elim, fun h ↦ (h hreach).elim⟩⟩
    dsimp only [G', R', RotationScheme.eulerChar] at hP hE hCeq hFeq ⊢; omega
  · have hCeq := hC.2 hreach
    have hsc := R.sameCycle_of_not_reachable_deleteEdge d₁ hreach
    have hFeq := hF.1 hsc
    refine ⟨?_, ⟨fun _ ↦ hreach, fun _ ↦ hsc⟩⟩
    dsimp only [G', R', RotationScheme.eulerChar] at hP hE hCeq hFeq ⊢; omega

/-- Edge-deletion heredity for `RotationScheme.deleteEdge`. -/
theorem RotationScheme.IsPlanarMap.deleteEdge [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (e : Sym2 V) : (R.deleteEdge e).IsPlanarMap := by
  classical
  unfold RotationScheme.deleteEdge
  split_ifs with he
  · rw [Iso.isPlanarMap_mapRotationScheme]
    exact (hP.deleteEdgeDart he.choose).1
  · rw [Iso.isPlanarMap_mapRotationScheme]; exact hP

/-- Spanning-subgraph heredity: if `H ≤ G` and `G` admits a genus-0 planar map `R`, then `H`
admits a genus-0 planar map obtained by deleting edges of `G \ H` one by one. -/
theorem RotationScheme.IsPlanarMap.exists_of_le [Finite V] {H G : SimpleGraph V} (hle : H ≤ G)
    {R : G.RotationScheme} (hP : R.IsPlanarMap) :
    ∃ RH : H.RotationScheme, RH.IsPlanarMap := by
  classical
  suffices ∀ (n : ℕ) (K : SimpleGraph V) (RK : K.RotationScheme),
      H ≤ K → RK.IsPlanarMap → Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) = n →
      ∃ RH : H.RotationScheme, RH.IsPlanarMap by
    exact this _ G R hle hP rfl
  intro n
  induction n with
  | zero =>
    intro K RK hHK hPK hdiff
    have hEq : K = H := by
      ext u v; refine ⟨fun hadj ↦ ?_, fun hadj ↦ hHK hadj⟩
      by_contra hnot
      have hne : (K.edgeSet \ H.edgeSet).Nonempty := ⟨s(u, v), hadj, hnot⟩
      have hpos : 0 < Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) :=
        Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
      omega
    subst hEq; exact ⟨RK, hPK⟩
  | succ n ih =>
    intro K RK hHK hPK hdiff
    have hpos : 0 < Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) := by omega
    obtain ⟨⟨e, heK, heH⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hHK' : H ≤ K.deleteEdges {e} := fun u v huv ↦
      deleteEdges_adj.mpr ⟨hHK huv, fun heq ↦ heH (heq ▸ huv)⟩
    have hdiff' : Nat.card ((K.deleteEdges {e}).edgeSet \ H.edgeSet : Set (Sym2 V)) = n := by
      have hEq : (K.deleteEdges {e}).edgeSet \ H.edgeSet = (K.edgeSet \ H.edgeSet) \ {e} := by
        ext x; simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
      have hcard : ∀ S : Set (Sym2 V), Nat.card S = S.ncard := fun _ ↦ (Set.ncard_def _).symm
      rw [hcard, hEq]
      rw [hcard] at hdiff
      have he_mem : e ∈ K.edgeSet \ H.edgeSet := ⟨heK, heH⟩
      have h1 := Set.ncard_sdiff_singleton_add_one he_mem (Set.toFinite _)
      omega
    exact ih (K.deleteEdges {e}) (RK.deleteEdge e) hHK' (hPK.deleteEdge e) hdiff'


end EulerCharacteristic
end SimpleGraph
end Unit48

section Unit49
-- PlaneEuler433.PlanarContract
/-!
# Edge Contraction in Planar Maps

This module establishes **planar edge contraction (`SimpleGraph.exists_isPlanarMap_contractEdge`)**:
contracting any edge `s(x, y)` of a finite genus-0 planar map `(G, R)` yields a genus-0 planar map
`R'` on `G.contractEdge s(x, y)` whose cyclic rotation agrees identically with `R` at every vertex
`z ∉ {x, y}` not adjacent to `y` (in particular, every vertex adjacent to neither `x` nor `y`).
-/

section

namespace SimpleGraph

/-! ### 1. Induced First-Return Permutations and Planar Edge Contraction -/

section FinitePlanarContraction

variable {α V : Type*}

/-- One-step first-return function of a permutation `f` restricted to `{x // x ≠ a ∧ x ≠ b}`. -/
private noncomputable def permSkipTwoFun (f : Equiv.Perm α) (a b : α)
    (x : {x : α // x ≠ a ∧ x ≠ b}) : {x : α // x ≠ a ∧ x ≠ b} := by
  classical
  exact if h1 : f x.1 ≠ a ∧ f x.1 ≠ b then ⟨f x.1, h1⟩
    else if h2 : f (f x.1) ≠ a ∧ f (f x.1) ≠ b then ⟨f (f x.1), h2⟩
    else ⟨f (f (f x.1)), by
      have h1' : f x.1 = a ∨ f x.1 = b := by
        by_contra h; push Not at h; exact h1 h
      have h2' : f (f x.1) = a ∨ f (f x.1) = b := by
        by_contra h; push Not at h; exact h2 h
      constructor <;> intro h3
      · rcases h1' with hfx | hfx <;> rcases h2' with hffx | hffx
        · exact x.2.1 ((f.injective (hfx.trans hffx.symm)).trans hfx)
        · exact x.2.2 ((f.injective (hfx.trans h3.symm)).trans hffx)
        · exact x.2.2 ((f.injective (f.injective (hffx.trans h3.symm))).trans hfx)
        · exact x.2.2 ((f.injective (hfx.trans hffx.symm)).trans hfx)
      · rcases h1' with hfx | hfx <;> rcases h2' with hffx | hffx
        · exact x.2.1 ((f.injective (hfx.trans hffx.symm)).trans hfx)
        · exact x.2.1 ((f.injective (f.injective (hffx.trans h3.symm))).trans hfx)
        · exact x.2.1 ((f.injective (hfx.trans h3.symm)).trans hffx)
        · exact x.2.2 ((f.injective (hfx.trans hffx.symm)).trans hfx)⟩

private lemma permSkipTwoFun_inv (f : Equiv.Perm α) (a b : α)
    (x : {x : α // x ≠ a ∧ x ≠ b}) :
    permSkipTwoFun f⁻¹ a b (permSkipTwoFun f a b x) = x := by
  classical
  have hinv : ∀ z : α, f⁻¹ (f z) = z := fun z ↦ f.symm_apply_apply z
  apply Subtype.ext
  unfold permSkipTwoFun
  by_cases h1 : f x.1 ≠ a ∧ f x.1 ≠ b
  · rw [dif_pos h1]
    have h1' : f⁻¹ (f x.1) ≠ a ∧ f⁻¹ (f x.1) ≠ b := by rw [hinv]; exact x.2
    rw [dif_pos h1']; exact hinv x.1
  · rw [dif_neg h1]
    by_cases h2 : f (f x.1) ≠ a ∧ f (f x.1) ≠ b
    · rw [dif_pos h2]
      have h1' : ¬ (f⁻¹ (f (f x.1)) ≠ a ∧ f⁻¹ (f (f x.1)) ≠ b) := by rw [hinv]; exact h1
      have h2' : f⁻¹ (f⁻¹ (f (f x.1))) ≠ a ∧ f⁻¹ (f⁻¹ (f (f x.1))) ≠ b := by
        rw [hinv, hinv]; exact x.2
      rw [dif_neg h1', dif_pos h2']
      dsimp only; rw [hinv, hinv]
    · rw [dif_neg h2]
      have h1' : ¬ (f⁻¹ (f (f (f x.1))) ≠ a ∧ f⁻¹ (f (f (f x.1))) ≠ b) := by rw [hinv]; exact h2
      have h2' : ¬ (f⁻¹ (f⁻¹ (f (f (f x.1)))) ≠ a ∧ f⁻¹ (f⁻¹ (f (f (f x.1)))) ≠ b) := by
        rw [hinv, hinv]; exact h1
      rw [dif_neg h1', dif_neg h2']
      dsimp only; rw [hinv, hinv, hinv]

/-- First-return permutation of `f` on `{x : α // x ≠ a ∧ x ≠ b}`. -/
private noncomputable def permSkipTwo (f : Equiv.Perm α) (a b : α) :
    Equiv.Perm {x : α // x ≠ a ∧ x ≠ b} where
  toFun := permSkipTwoFun f a b
  invFun := permSkipTwoFun f⁻¹ a b
  left_inv := permSkipTwoFun_inv f a b
  right_inv x := by simpa using permSkipTwoFun_inv f⁻¹ a b x

private lemma permSkipTwo_apply_of_ne (f : Equiv.Perm α) (a b : α)
    {x : {x : α // x ≠ a ∧ x ≠ b}} (h : f x.1 ≠ a ∧ f x.1 ≠ b) :
    (permSkipTwo f a b x).1 = f x.1 := by
  classical
  change (permSkipTwoFun f a b x).1 = f x.1
  unfold permSkipTwoFun
  rw [dif_pos h]

private lemma permSkipTwo_sameCycle_iff (f : Equiv.Perm α) (a b : α)
    (x y : {x : α // x ≠ a ∧ x ≠ b}) :
    (permSkipTwo f a b).SameCycle x y ↔ f.SameCycle x.1 y.1 := by
  classical
  have hstep_fwd : ∀ z : {x : α // x ≠ a ∧ x ≠ b},
      f.SameCycle z.1 (permSkipTwo f a b z).1 := fun z ↦ by
    change f.SameCycle z.1 (permSkipTwoFun f a b z).1
    unfold permSkipTwoFun
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩
    · exact ⟨3, by
        rw [show (3 : ℤ) = 1 + (1 + 1) from rfl, zpow_add, zpow_add, zpow_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]⟩
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih.trans (hstep_fwd _)
    | pred n ih =>
      have hst := hstep_fwd ((permSkipTwo f a b ^ (-(n : ℤ) - 1)) x)
      have heq : permSkipTwo f a b ((permSkipTwo f a b ^ (-(n : ℤ) - 1)) x) =
          (permSkipTwo f a b ^ (-(n : ℤ))) x := by
        conv_rhs =>
          rw [show -(n : ℤ) = (1 : ℤ) + (-(n : ℤ) - 1) by omega, zpow_add, zpow_one,
            Equiv.Perm.mul_apply]
      rw [heq] at hst
      exact ih.trans hst.symm
  · intro hsc
    have hnat : ∀ (n : ℕ) (u v : {x : α // x ≠ a ∧ x ≠ b}),
        (f ^ n) u.1 = v.1 → (permSkipTwo f a b).SameCycle u v := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u v hfn
        cases n with
        | zero =>
          have : u = v := Subtype.ext (by simpa using hfn)
          subst this; exact Equiv.Perm.SameCycle.rfl
        | succ m =>
          have h1 : (f ^ (m + 1)) u.1 = (f ^ m) (f u.1) := by
            rw [pow_succ, Equiv.Perm.mul_apply]
          rw [h1] at hfn
          by_cases hc1 : f u.1 ≠ a ∧ f u.1 ≠ b
          · let u1 : {x : α // x ≠ a ∧ x ≠ b} := ⟨f u.1, hc1⟩
            have hu1 : permSkipTwo f a b u = u1 := Subtype.ext (permSkipTwo_apply_of_ne f a b hc1)
            have hsc1 : (permSkipTwo f a b).SameCycle u u1 := ⟨1, by simpa using hu1⟩
            exact hsc1.trans (ih m (by omega) u1 v hfn)
          · cases m with
            | zero =>
              exfalso; simp only [pow_zero, Equiv.Perm.one_apply] at hfn
              exact hc1 (hfn ▸ v.2)
            | succ m' =>
              have h2 : (f ^ (m' + 1)) (f u.1) = (f ^ m') (f (f u.1)) := by
                rw [pow_succ, Equiv.Perm.mul_apply]
              rw [h2] at hfn
              by_cases hc2 : f (f u.1) ≠ a ∧ f (f u.1) ≠ b
              · let u2 : {x : α // x ≠ a ∧ x ≠ b} := ⟨f (f u.1), hc2⟩
                have hu2 : permSkipTwo f a b u = u2 := by
                  apply Subtype.ext; change (permSkipTwoFun f a b u).1 = f (f u.1)
                  unfold permSkipTwoFun
                  rw [dif_neg hc1,
                    dif_pos hc2]
                have hsc2 : (permSkipTwo f a b).SameCycle u u2 := ⟨1, by simpa using hu2⟩
                exact hsc2.trans (ih m' (by omega) u2 v hfn)
              · cases m' with
                | zero =>
                  exfalso; simp only [pow_zero, Equiv.Perm.one_apply] at hfn
                  exact hc2 (hfn ▸ v.2)
                | succ m'' =>
                  have h3 : (f ^ (m'' + 1)) (f (f u.1)) = (f ^ m'') (f (f (f u.1))) := by
                    rw [pow_succ, Equiv.Perm.mul_apply]
                  rw [h3] at hfn
                  let u3 : {x : α // x ≠ a ∧ x ≠ b} := permSkipTwo f a b u
                  have hu3 : u3.1 = f (f (f u.1)) := by
                    change (permSkipTwoFun f a b u).1 = f (f (f u.1))
                    unfold permSkipTwoFun
                    rw [dif_neg hc1,
                      dif_neg hc2]
                  have hsc3 : (permSkipTwo f a b).SameCycle u u3 := ⟨1, by simp [u3]⟩
                  exact hsc3.trans (ih m'' (by omega) u3 v (hu3.symm ▸ hfn))
    rcases hsc with ⟨k, hk⟩
    cases k with
    | ofNat n => exact hnat n x y (by simpa using hk)
    | negSucc n =>
      have hk' : (f ^ (n + 1)) y.1 = x.1 := by
        have h1 : (f ^ ((n + 1 : ℕ) : ℤ)) ((f ^ Int.negSucc n) x.1) = x.1 := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add,
            show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Equiv.Perm.one_apply]
        rw [hk, zpow_natCast] at h1
        exact h1
      exact (hnat (n + 1) y x hk').symm

private lemma permOrbitCount_permSkipTwo_of_twoCycle [Finite α] (f : Equiv.Perm α) {a b : α}
    (h2c : f a = b ∧ f b = a) :
    permOrbitCount (permSkipTwo f a b) + 1 = permOrbitCount f := by
  classical
  let Q₀ := Quotient (Equiv.Perm.SameCycle.setoid (permSkipTwo f a b))
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let ι : Q₀ → Q := Quotient.map' Subtype.val fun _ _ h ↦ (permSkipTwo_sameCycle_iff f a b _ _).mp h
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ by
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    exact Quotient.sound ((permSkipTwo_sameCycle_iff f a b x y).mpr (Quotient.exact hq))
  let qa : Q := ⟦a⟧
  have hrange : Set.range ι = {q : Q | q ≠ qa} := by
    ext q
    constructor
    · rintro ⟨q₀, rfl⟩ heq
      rcases Quotient.exists_rep q₀ with ⟨x, rfl⟩
      have hsc : f.SameCycle x.1 a := Quotient.exact heq
      have hclosed : ∀ k : ℤ, (f ^ k) a = a ∨ (f ^ k) a = b := fun k ↦ by
        induction k using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h | h
          · rw [h, h2c.1]; exact Or.inr rfl
          · rw [h, h2c.2]; exact Or.inl rfl
        | pred n ih =>
          rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply]
          have hfa_inv : f⁻¹ a = b := f.injective ((f.apply_symm_apply a).trans h2c.2.symm)
          have hfb_inv : f⁻¹ b = a := f.injective ((f.apply_symm_apply b).trans h2c.1.symm)
          rcases ih with h | h
          · rw [h, hfa_inv]; exact Or.inr rfl
          · rw [h, hfb_inv]; exact Or.inl rfl
      rcases hsc.symm with ⟨k, hk⟩
      rcases hclosed k with h | h
      · exact x.2.1 (hk.symm.trans h)
      · exact x.2.2 (hk.symm.trans h)
    · intro hne
      rcases Quotient.exists_rep q with ⟨z, rfl⟩
      have hza : z ≠ a := fun h ↦ hne (h ▸ rfl)
      have hzb : z ≠ b := fun h ↦ hne (Quotient.sound (h ▸ ⟨1, by simpa using h2c.2⟩))
      exact ⟨⟦⟨z, hza, hzb⟩⟧, rfl⟩
  have hcard_range : Nat.card Q₀ = Nat.card {q : Q | q ≠ qa} := by
    rw [← hrange]; exact (Nat.card_range_of_injective hι_inj).symm
  have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ qa) (Set.toFinite _)
  rw [← Set.compl_eq_univ_sdiff] at h1
  rw [permOrbitCount_def, permOrbitCount_def, hcard_range]
  have heqS : ({q : Q | q ≠ qa} : Set Q) = ({qa}ᶜ : Set Q) := by ext x; simp
  rw [heqS]
  simpa [Set.ncard_def, Set.ncard_univ, ENat.card_eq_coe_natCard, ENat.toNat_natCast] using h1

private lemma permOrbitCount_permSkipTwo_of_not_twoCycle (f : Equiv.Perm α) {a b : α}
    (ha_ne : f a ≠ a) (hb_ne : f b ≠ b) (hnot : ¬ (f a = b ∧ f b = a)) :
    permOrbitCount (permSkipTwo f a b) = permOrbitCount f := by
  classical
  let Q₀ := Quotient (Equiv.Perm.SameCycle.setoid (permSkipTwo f a b))
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let ι : Q₀ → Q := Quotient.map' Subtype.val fun _ _ h ↦ (permSkipTwo_sameCycle_iff f a b _ _).mp h
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ by
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    exact Quotient.sound ((permSkipTwo_sameCycle_iff f a b x y).mpr (Quotient.exact hq))
  have hι_surj : Function.Surjective ι := fun q ↦ by
    rcases Quotient.exists_rep q with ⟨z, rfl⟩
    by_cases hz : z ≠ a ∧ z ≠ b
    · exact ⟨⟦⟨z, hz⟩⟧, rfl⟩
    · have hzab : z = a ∨ z = b := by by_contra h; push Not at h; exact hz h
      have hex_out : ∃ w : α, (w ≠ a ∧ w ≠ b) ∧ f.SameCycle w z := by
        rcases hzab with hza | hzb
        · rw [hza]
          by_cases hfa : f a = b
          · have hfb : f b ≠ a := fun h ↦ hnot ⟨hfa, h⟩
            exact ⟨f b, ⟨hfb, hb_ne⟩, Equiv.Perm.SameCycle.symm
              ⟨2, by
                rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfa]⟩⟩
          · exact ⟨f a, ⟨ha_ne, hfa⟩, Equiv.Perm.SameCycle.symm ⟨1, by simp⟩⟩
        · rw [hzb]
          by_cases hfb : f b = a
          · have hfa : f a ≠ b := fun h ↦ hnot ⟨h, hfb⟩
            exact ⟨f a, ⟨ha_ne, hfa⟩, Equiv.Perm.SameCycle.symm
              ⟨2, by
                rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfb]⟩⟩
          · exact ⟨f b, ⟨hfb, hb_ne⟩, Equiv.Perm.SameCycle.symm ⟨1, by simp⟩⟩
      obtain ⟨w, hw, hsc⟩ := hex_out
      exact ⟨⟦⟨w, hw⟩⟧, Quotient.sound hsc⟩
  rw [permOrbitCount_def, permOrbitCount_def]
  exact Nat.card_congr (Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩)

/-- Single-edge contraction in a finite planar map when the contracted endpoints share no common
neighbor (`G.neighborSet x ∩ G.neighborSet y = ∅`): produces a genus-0 planar map on
`G.contractEdge s(x, y)` whose cyclic rotation is identical to `R` at every vertex `z ∉ {x, y}`. -/
private theorem exists_isPlanarMap_contractEdge_of_disjoint_nbhd [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {x y : V} (hxy : G.Adj x y)
    (hdisj : G.neighborSet x ∩ G.neighborSet y = ∅) :
    ∃ R' : (G.contractEdge s(x, y)).RotationScheme,
      R'.IsPlanarMap ∧
      ∀ (d : G.Dart) (h1 : d.fst ≠ x ∧ d.fst ≠ y) (h2 : d.snd ≠ x ∧ d.snd ≠ y),
        let π := contractProj s(x, y)
        let d' : (G.contractEdge s(x, y)).Dart :=
          ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
            ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp hp with heq | hpair
              · exact d.adj.ne heq
              · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact h1.1 rfl
                · exact h1.2 rfl,
              d.fst, d.snd, d.adj, rfl, rfl⟩⟩
        (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd := by
  classical
  let e : Sym2 V := s(x, y)
  let H := G.contractEdge e
  let π := contractProj e
  let d₀ : G.Dart := ⟨(x, y), hxy⟩
  have hd₀_ne : d₀ ≠ d₀.symm := fun h ↦ hxy.ne (congrArg (fun z : G.Dart ↦ z.fst) h)
  have hπ_xy : π x = π y := contractProj_eq_iff.mpr (Or.inr rfl)
  have hπ_eq_x : ∀ w : V, π w = π x ↔ w = x ∨ w = y := fun w ↦ by
    rw [contractProj_eq_iff]
    constructor
    · rintro (rfl | hp)
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr Sym2.eq_swap
  have hdisj' : ∀ w : V, ¬ (G.Adj x w ∧ G.Adj y w) := fun w hw ↦ by
    have : w ∈ G.neighborSet x ∩ G.neighborSet y := hw
    rw [hdisj] at this; exact this
  -- Bijection `eDart : H.Dart ≃ {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm}`
  have hproj_adj : ∀ d : G.Dart, d ≠ d₀ → d ≠ d₀.symm → H.Adj (π d.fst) (π d.snd) :=
    fun d h1 h2 ↦ contractEdge_adj_iff.mpr ⟨fun hp ↦ by
      rcases contractProj_eq_iff.mp hp with heq | hpair
      · exact d.adj.ne heq
      · rcases Sym2.eq_iff.mp hpair with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · exact h1 (Dart.ext _ _ (Prod.ext hf hs))
        · exact h2 (Dart.ext _ _ (Prod.ext hf hs)),
      d.fst, d.snd, d.adj, rfl, rfl⟩
  have hlift_uniq : ∀ dH : H.Dart,
      ∃! d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm},
        π d.1.fst = dH.fst ∧ π d.1.snd = dH.snd := fun dH ↦ by
    obtain ⟨hne, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp dH.adj
    have hd_ne1 : (⟨(a, b), hab⟩ : G.Dart) ≠ d₀ := fun h ↦
      hne (ha.symm.trans ((congrArg (fun z : G.Dart ↦ π z.fst) h).trans
        (hπ_xy.trans ((congrArg (fun z : G.Dart ↦ π z.snd) h).symm.trans hb))))
    have hd_ne2 : (⟨(a, b), hab⟩ : G.Dart) ≠ d₀.symm := fun h ↦
      hne (ha.symm.trans ((congrArg (fun z : G.Dart ↦ π z.fst) h).trans
        (hπ_xy.symm.trans ((congrArg (fun z : G.Dart ↦ π z.snd) h).symm.trans hb))))
    refine ⟨⟨⟨(a, b), hab⟩, hd_ne1, hd_ne2⟩, ⟨ha, hb⟩, ?_⟩
    rintro ⟨d', hd1', hd2'⟩ ⟨ha', hb'⟩
    apply Subtype.ext; apply Dart.ext
    have ha_eq : d'.fst = a := by
      rcases contractProj_eq_iff.mp (ha'.trans ha.symm) with h | hp
      · exact h
      · exfalso
        have hbeq : d'.snd = b := by
          rcases contractProj_eq_iff.mp (hb'.trans hb.symm) with h | hpb
          · exact h
          · exfalso
            have h1 : π d'.fst = π x := by
              rcases Sym2.eq_iff.mp hp with ⟨h1', _⟩ | ⟨h1', _⟩
              · rw [h1']
              · rw [h1', hπ_xy]
            have h2 : π d'.snd = π x := by
              rcases Sym2.eq_iff.mp hpb with ⟨h2', _⟩ | ⟨h2', _⟩
              · rw [h2']
              · rw [h2', hπ_xy]
            exact hne (ha'.symm.trans (h1.trans (h2.symm.trans hb')))
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisj' b ⟨h1 ▸ hbeq ▸ d'.adj, h2 ▸ hab⟩
        · exact hdisj' b ⟨h2 ▸ hab, h1 ▸ hbeq ▸ d'.adj⟩
    have hb_eq : d'.snd = b := by
      rcases contractProj_eq_iff.mp (hb'.trans hb.symm) with h | hp
      · exact h
      · exfalso
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisj' a ⟨(h1 ▸ ha_eq ▸ d'.adj).symm, (h2 ▸ hab).symm⟩
        · exact hdisj' a ⟨(h2 ▸ hab).symm, (h1 ▸ ha_eq ▸ d'.adj).symm⟩
    exact Prod.ext ha_eq hb_eq
  let eDart : H.Dart ≃ {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm} :=
    { toFun := fun dH ↦ (hlift_uniq dH).choose
      invFun := fun d ↦ ⟨(π d.1.fst, π d.1.snd), hproj_adj d.1 d.2.1 d.2.2⟩
      left_inv := fun dH ↦ Dart.ext _ _ (Prod.ext (hlift_uniq dH).choose_spec.1.1
        (hlift_uniq dH).choose_spec.1.2)
      right_inv := fun d ↦ ((hlift_uniq _).choose_spec.2 d ⟨rfl, rfl⟩).symm }
  have heDart_symm : ∀ d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm},
      eDart (eDart.symm d).symm = ⟨d.1.symm,
        fun h ↦ d.2.2 (by simpa using congrArg Dart.symm h),
        fun h ↦ d.2.1 (by simpa using congrArg Dart.symm h)⟩ := fun d ↦ by
    apply eDart.symm.injective
    rw [eDart.symm_apply_apply]; rfl
  -- Define spliced rotation permutation `τ := R.rot * swap d₀ d₀.symm` and skip `{d₀, d₀.symm}`
  let τ : Equiv.Perm G.Dart := R.rot * Equiv.swap d₀ d₀.symm
  have hτ_fst : ∀ d : G.Dart, π (τ d).fst = π d.fst := fun d ↦ by
    change π (R.rot (Equiv.swap d₀ d₀.symm d)).fst = π d.fst
    rw [R.fst_rot]
    by_cases h1 : d = d₀
    · subst h1; simp [d₀, hπ_xy]
    · by_cases h2 : d = d₀.symm
      · subst h2; simp [d₀, hπ_xy]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let σ : Equiv.Perm {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm} := permSkipTwo τ d₀ d₀.symm
  have hσ_fst : ∀ d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm}, π (σ d).1.fst = π d.1.fst := by
    intro d
    change π (permSkipTwoFun τ d₀ d₀.symm d).1.fst = π d.1.fst
    unfold permSkipTwoFun
    split_ifs <;> simp [hτ_fst]
  have hτ_trans : ∀ d₁ d₂ : G.Dart, π d₁.fst = π d₂.fst → τ.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    have hτ_sc_rot : ∀ a b : G.Dart, R.rot.SameCycle a b →
        (a.fst ≠ x ∧ a.fst ≠ y → τ.SameCycle a b) := by
      intro a b hsc hne
      rcases hsc with ⟨k, rfl⟩
      have hpow : ∀ m : ℤ, (τ ^ m) a = (R.rot ^ m) a := fun m ↦ by
        have hfst_rot : ∀ n : ℤ, ((R.rot ^ n) a).fst = a.fst := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, R.fst_rot, ih]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply]
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            have hri : R.rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)) = (R.rot ^ (-(r : ℤ))) a :=
              R.rot.apply_symm_apply _
            rw [hri] at h3
            exact h3.symm.trans ih
        induction m using Int.induction_on with
        | zero => rfl
        | succ r ih =>
          rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one, zpow_add, zpow_one]
          change τ ((τ ^ (r : ℤ)) a) = R.rot ((R.rot ^ (r : ℤ)) a)
          rw [ih]
          have h1 : (R.rot ^ (r : ℤ)) a ≠ d₀ := fun h ↦ hne.1 ((hfst_rot r).symm.trans
            (congrArg (fun z : G.Dart ↦ z.fst) h))
          have h2 : (R.rot ^ (r : ℤ)) a ≠ d₀.symm := fun h ↦ hne.2 ((hfst_rot r).symm.trans
            (congrArg (fun z : G.Dart ↦ z.fst) h))
          change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ (r : ℤ)) a)) = _
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        | pred r ih =>
          rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one, zpow_add,
            zpow_neg_one]
          change τ⁻¹ ((τ ^ (-(r : ℤ))) a) = R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)
          rw [ih]
          have hinv : τ⁻¹ = Equiv.swap d₀ d₀.symm * R.rot⁻¹ := by
            simp [τ, mul_inv_rev]
          rw [hinv, Equiv.Perm.mul_apply]
          have hri : R.rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)) = (R.rot ^ (-(r : ℤ))) a :=
            R.rot.apply_symm_apply _
          have h1 : R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a) ≠ d₀ := fun h ↦ by
            have h0 := congrArg (fun z : G.Dart ↦ z.fst) h
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            rw [hri, hfst_rot] at h3
            exact hne.1 (h3.trans h0)
          have h2 : R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a) ≠ d₀.symm := fun h ↦ by
            have h0 := congrArg (fun z : G.Dart ↦ z.fst) h
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            rw [hri, hfst_rot] at h3
            exact hne.2 (h3.trans h0)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact ⟨k, hpow k⟩
    by_cases hx1 : d₁.fst = x ∨ d₁.fst = y
    · have hreach_d0 : ∀ d : G.Dart, d.fst = x ∨ d.fst = y → τ.SameCycle d d₀ := by
        intro d hd
        have hstep_to_d0 : ∀ (u : G.Dart) (hu : u.fst = x ∨ u.fst = y),
            ∃ k : ℕ, (τ ^ k) u = d₀ ∨ (τ ^ k) u = d₀.symm := by
          intro u hu
          have hsc : R.rot.SameCycle u (if u.fst = x then d₀ else d₀.symm) := by
            apply R.sameCycle_of_fst_eq
            split_ifs with h
            · exact h
            · exact hu.resolve_left h
          have hex : ∃ k : ℕ, (R.rot ^ k) u = d₀ ∨ (R.rot ^ k) u = d₀.symm := by
            have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
            obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
            refine ⟨k, ?_⟩
            split_ifs at hk <;> [exact Or.inl hk; exact Or.inr hk]
          let k₀ := Nat.find hex
          have hk₀ := Nat.find_spec hex
          have heq_pow : ∀ j ≤ k₀, (τ ^ j) u = (R.rot ^ j) u := fun j hj ↦ by
            induction j with
            | zero => rfl
            | succ r ih =>
              have hr_lt : r < k₀ := by omega
              have hnot := Nat.find_min hex hr_lt
              push Not at hnot
              rw [pow_succ' τ r, pow_succ' R.rot r]
              change τ ((τ ^ r) u) = R.rot ((R.rot ^ r) u)
              rw [ih (by omega)]
              change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ r) u)) = _
              rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
          exact ⟨k₀, (heq_pow k₀ le_rfl).symm ▸ hk₀⟩
        have hsc_0 : τ.SameCycle d₀ d₀.symm := by
          have hex : ∃ k : ℕ, 0 < k ∧ (R.rot ^ k) d₀.symm = d₀.symm := by
            have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
            exact ⟨orderOf R.rot, orderOf_pos R.rot, by rw [pow_orderOf_eq_one]; rfl⟩
          let m := Nat.find hex
          obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
          have hpow_m : ∀ j, 1 ≤ j → j ≤ m → (τ ^ j) d₀ = (R.rot ^ j) d₀.symm := fun j hj1 hjm ↦ by
            induction j with
            | zero => omega
            | succ r ih =>
              by_cases hr0 : r = 0
              · subst hr0; simp [τ]
              · have hr_lt : r < m := by omega
                have hne_s : (R.rot ^ r) d₀.symm ≠ d₀.symm := fun h ↦
                  Nat.find_min hex hr_lt ⟨by omega, h⟩
                have hne_0 : (R.rot ^ r) d₀.symm ≠ d₀ := fun h ↦ by
                  have hfst_r : ((R.rot ^ r) d₀.symm).fst = y := by
                    clear ih hne_s h hjm hr_lt hj1 hr0
                    induction r with
                    | zero => rfl
                    | succ s ihs =>
                      rw [pow_succ' R.rot s]
                      change (R.rot ((R.rot ^ s) d₀.symm)).fst = y
                      rw [R.fst_rot, ihs]
                  exact hxy.ne (hfst_r.symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h)).symm
                rw [pow_succ' τ r, pow_succ' R.rot r]
                change τ ((τ ^ r) d₀) = R.rot ((R.rot ^ r) d₀.symm)
                rw [ih (by omega) (by omega)]
                change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ r) d₀.symm)) = _
                rw [Equiv.swap_apply_of_ne_of_ne hne_0 hne_s]
          exact ⟨(m : ℤ), by rw [zpow_natCast, hpow_m m hm_pos le_rfl, hm_eq]⟩
        obtain ⟨k, hk | hk⟩ := hstep_to_d0 d hd
        · exact ⟨(k : ℤ), by simpa using hk⟩
        · have hsc' : τ.SameCycle d d₀.symm := ⟨(k : ℤ), by simpa using hk⟩
          exact hsc'.trans hsc_0.symm
      have hx2 : d₂.fst = x ∨ d₂.fst = y :=
        (hπ_eq_x d₂.fst).mp (hfst.symm.trans ((hπ_eq_x d₁.fst).mpr hx1))
      exact (hreach_d0 d₁ hx1).trans (hreach_d0 d₂ hx2).symm
    · push Not at hx1
      have hfst_eq : d₁.fst = d₂.fst := by
        rcases contractProj_eq_iff.mp hfst with h | hp
        · exact h
        · exfalso
          rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hx1.1 rfl
          · exact hx1.2 rfl
      exact hτ_sc_rot d₁ d₂ (R.sameCycle_of_fst_eq hfst_eq) hx1
  let R' : H.RotationScheme :=
    { rot := eDart.symm.permCongr σ
      fst_rot := fun dH ↦ by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm]
        have h1 := hσ_fst (eDart dH)
        change π (σ (eDart dH)).1.fst = dH.fst
        rw [h1]
        exact (hlift_uniq dH).choose_spec.1.1
      sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
        have hfst' : π (eDart d₁).1.fst = π (eDart d₂).1.fst :=
          (hlift_uniq d₁).choose_spec.1.1.trans (hfst.trans (hlift_uniq d₂).choose_spec.1.1.symm)
        have hsc_σ : σ.SameCycle (eDart d₁) (eDart d₂) :=
          (permSkipTwo_sameCycle_iff τ d₀ d₀.symm _ _).mpr (hτ_trans _ _ hfst')
        rcases hsc_σ with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hp : (eDart.symm.permCongr σ) ^ k = eDart.symm.permCongr (σ ^ k) :=
          (map_zpow (Equiv.permCongrHom eDart.symm) σ k).symm
        rw [hp, Equiv.permCongr_apply, Equiv.symm_symm, hk, eDart.symm_apply_apply] }
  -- Key identity: `eDart.permCongr R'.facePerm = permSkipTwo R.facePerm d₀ d₀.symm`
  have hfp_eq : eDart.permCongr R'.facePerm = permSkipTwo R.facePerm d₀ d₀.symm := by
    apply Equiv.ext; intro d; apply Subtype.ext
    have hrot_app : eDart (R'.rot (eDart.symm d).symm) = σ (eDart (eDart.symm d).symm) := by
      simp [R', Equiv.permCongr_apply]
    change (eDart (R'.rot (eDart.symm d).symm)).1 = (permSkipTwo R.facePerm d₀ d₀.symm d).1
    rw [hrot_app, heDart_symm]
    change (permSkipTwoFun τ d₀ d₀.symm _).1 = (permSkipTwoFun R.facePerm d₀ d₀.symm d).1
    unfold permSkipTwoFun
    have hτ1 : τ d.1.symm = R.facePerm d.1 := by
      change R.rot (Equiv.swap d₀ d₀.symm d.1.symm) = R.rot d.1.symm
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ d.2.2 (by simpa using congrArg Dart.symm h))
        (fun h ↦ d.2.1 (by simpa using congrArg Dart.symm h))]
    have hτd0 : τ d₀ = R.facePerm d₀ := by
      change R.rot (Equiv.swap d₀ d₀.symm d₀) = R.rot d₀.symm
      rw [Equiv.swap_apply_left]
    have hτd0s : τ d₀.symm = R.facePerm d₀.symm := by
      change R.rot (Equiv.swap d₀ d₀.symm d₀.symm) = R.rot d₀
      rw [Equiv.swap_apply_right]
    by_cases h1 : R.facePerm d.1 ≠ d₀ ∧ R.facePerm d.1 ≠ d₀.symm
    · have h1L : τ d.1.symm ≠ d₀ ∧ τ d.1.symm ≠ d₀.symm := by rw [hτ1]; exact h1
      rw [dif_pos h1L, dif_pos h1]
      exact hτ1
    · have h1L : ¬ (τ d.1.symm ≠ d₀ ∧ τ d.1.symm ≠ d₀.symm) := by rw [hτ1]; exact h1
      have h1' : R.facePerm d.1 = d₀ ∨ R.facePerm d.1 = d₀.symm := by
        by_contra h; push Not at h; exact h1 h
      have hτ2 : τ (τ d.1.symm) = R.facePerm (R.facePerm d.1) := by
        rw [hτ1]
        rcases h1' with h | h
        · rw [h, hτd0]
        · rw [h, hτd0s]
      by_cases h2 : R.facePerm (R.facePerm d.1) ≠ d₀ ∧ R.facePerm (R.facePerm d.1) ≠ d₀.symm
      · have h2L : τ (τ d.1.symm) ≠ d₀ ∧ τ (τ d.1.symm) ≠ d₀.symm := by rw [hτ2]; exact h2
        rw [dif_neg h1L, dif_pos h2L,
          dif_neg h1, dif_pos h2]
        exact hτ2
      · have h2L : ¬ (τ (τ d.1.symm) ≠ d₀ ∧ τ (τ d.1.symm) ≠ d₀.symm) := by rw [hτ2]; exact h2
        have h2' : R.facePerm (R.facePerm d.1) = d₀ ∨ R.facePerm (R.facePerm d.1) = d₀.symm := by
          by_contra h; push Not at h; exact h2 h
        have hτ3 : τ (τ (τ d.1.symm)) = R.facePerm (R.facePerm (R.facePerm d.1)) := by
          rw [hτ2]
          rcases h2' with h | h
          · rw [h, hτd0]
          · rw [h, hτd0s]
        rw [dif_neg h1L, dif_neg h2L,
          dif_neg h1, dif_neg h2]
        exact hτ3
  -- Euler characteristic preservation: `V' = V - 1`, `E' = E - 1`, `F' = F`, `C' = C`
  have hV : Nat.card (Quotient (edgeSetoid e)) + 1 = Nat.card V :=
    hxy.natCard_quotient_edgeSetoid_add_one
  have hE : Nat.card H.edgeSet + 1 = Nat.card G.edgeSet := by
    have h1 := hxy.ncard_edgeSet_eq_ncard_contractEdge_add
    rw [hdisj, Set.ncard_empty, add_zero] at h1
    simpa only [Set.ncard_def, Nat.card_coe_set_eq] using h1.symm
  have hC : compCount H = compCount G := by
    have hreach_rep : ∀ w (q : Quotient (edgeSetoid e)), π w = q →
        G.Reachable q.exists_rep.choose w := fun w q hq ↦ by
      rcases contractProj_eq_iff.mp (q.exists_rep.choose_spec.trans hq.symm) with h | hp
      · exact h ▸ Reachable.rfl
      · rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hxy.reachable
        · rw [h1, h2]; exact hxy.symm.reachable
    have hlift_H : ∀ (q₁ q₂ : Quotient (edgeSetoid e)), H.Walk q₁ q₂ →
        G.connectedComponentMk q₁.exists_rep.choose =
          G.connectedComponentMk q₂.exists_rep.choose := by
      intro q₁ q₂ p
      induction p with
      | nil => rfl
      | cons hadj _ ih =>
        obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
        exact (ConnectedComponent.eq.mpr
          ((hreach_rep a _ ha).trans (hab.reachable.trans (hreach_rep b _ hb).symm))).trans ih
    have hlift_G : ∀ (a b : V), G.Walk a b →
        H.connectedComponentMk (π a) = H.connectedComponentMk (π b) := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons u v _ hab _ ih =>
        by_cases hp : π u = π v
        · exact (congrArg H.connectedComponentMk hp).trans ih
        · exact (ConnectedComponent.eq.mpr
            (contractEdge_adj_iff.mpr ⟨hp, u, v, hab, rfl, rfl⟩).reachable).trans ih
    refine Nat.card_congr
      { toFun := ConnectedComponent.lift (fun q ↦ G.connectedComponentMk q.exists_rep.choose)
          (fun q₁ q₂ p _ ↦ hlift_H q₁ q₂ p)
        invFun := ConnectedComponent.lift (fun v ↦ H.connectedComponentMk (π v))
          (fun a b p _ ↦ hlift_G a b p)
        left_inv := fun c ↦ ConnectedComponent.ind (fun q ↦ by
          change H.connectedComponentMk (π q.exists_rep.choose) = H.connectedComponentMk q
          rw [show π q.exists_rep.choose = q from q.exists_rep.choose_spec]) c
        right_inv := fun c ↦ ConnectedComponent.ind (fun v ↦ by
          change G.connectedComponentMk (π v).exists_rep.choose = G.connectedComponentMk v
          exact ConnectedComponent.eq.mpr (hreach_rep v (π v) rfl)) c }
  have hface_ne1 : R.facePerm d₀ ≠ d₀ := fun h ↦
    hxy.ne ((congrArg (fun z : G.Dart ↦ z.fst) h).symm.trans (R.fst_rot d₀.symm))
  have hface_ne2 : R.facePerm d₀.symm ≠ d₀.symm := fun h ↦
    hxy.ne ((R.fst_rot d₀).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have h2c_iff : (R.facePerm d₀ = d₀.symm ∧ R.facePerm d₀.symm = d₀) ↔
      (∀ w, ¬ H.Adj (π x) w) := by
    constructor
    · rintro ⟨h1, h2⟩ w hadj
      obtain ⟨hne, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
      have ha_xy : a = x ∨ a = y := (hπ_eq_x a).mp ha
      have hb_not : b ≠ x ∧ b ≠ y :=
        ⟨fun h ↦ hne (((hπ_eq_x b).mpr (.inl h)).symm.trans hb),
         fun h ↦ hne (((hπ_eq_x b).mpr (.inr h)).symm.trans hb)⟩
      rcases ha_xy with hax | hay
      · have hab' : G.Adj x b := hax ▸ hab
        have hrot_d0 : R.rot d₀ = d₀ := h2
        have hsc := R.sameCycle_of_fst_eq (show (⟨(x, b), hab'⟩ : G.Dart).fst = d₀.fst from rfl)
        rcases hsc.symm with ⟨k, hk⟩
        have hfix : ∀ n : ℤ, (R.rot ^ n) d₀ = d₀ := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, ih, hrot_d0]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, ih]
            exact R.rot.injective ((R.rot.apply_symm_apply d₀).trans hrot_d0.symm)
        exact hb_not.2 (congrArg (fun z : G.Dart ↦ z.snd) (hk.symm.trans (hfix k)))
      · have hab' : G.Adj y b := hay ▸ hab
        have hrot_d0s : R.rot d₀.symm = d₀.symm := h1
        have hsc := R.sameCycle_of_fst_eq
          (show (⟨(y, b), hab'⟩ : G.Dart).fst = d₀.symm.fst from rfl)
        rcases hsc.symm with ⟨k, hk⟩
        have hfix : ∀ n : ℤ, (R.rot ^ n) d₀.symm = d₀.symm := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, ih, hrot_d0s]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, ih]
            exact R.rot.injective ((R.rot.apply_symm_apply d₀.symm).trans hrot_d0s.symm)
        exact hb_not.1 (congrArg (fun z : G.Dart ↦ z.snd) (hk.symm.trans (hfix k)))
    · intro hiso
      have huniq_x : ∀ d : G.Dart, d.fst = x → d = d₀ := fun d hd ↦ by
        by_cases hsy : d.snd = y
        · exact Dart.ext _ _ (Prod.ext hd hsy)
        · exfalso; apply hiso (π d.snd)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases (hπ_eq_x d.snd).mp hp.symm with h | h
            · exact d.adj.ne (hd.trans h.symm)
            · exact hsy h, x, d.snd, hd ▸ d.adj, rfl, rfl⟩
      have huniq_y : ∀ d : G.Dart, d.fst = y → d = d₀.symm := fun d hd ↦ by
        by_cases hsx : d.snd = x
        · exact Dart.ext _ _ (Prod.ext hd hsx)
        · exfalso; apply hiso (π d.snd)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases (hπ_eq_x d.snd).mp hp.symm with h | h
            · exact hsx h
            · exact d.adj.ne (hd.trans h.symm), y, d.snd, hd ▸ d.adj, hπ_xy.symm, rfl⟩
      exact ⟨huniq_y (R.rot d₀.symm) (R.fst_rot _), huniq_x (R.rot d₀) (R.fst_rot _)⟩
  have hiso_eq : isoCount G + (if ∀ w, ¬ H.Adj (π x) w then 1 else 0) = isoCount H := by
    change Nat.card {v : V // ∀ w, ¬ G.Adj v w} + _ =
      Nat.card {q : Quotient (edgeSetoid e) // ∀ w, ¬ H.Adj q w}
    have hnot_iso_xy : ∀ v : V, (∀ w, ¬ G.Adj v w) → v ≠ x ∧ v ≠ y := fun v hv ↦
      ⟨fun h ↦ hv y (h ▸ hxy), fun h ↦ hv x (h ▸ hxy.symm)⟩
    let IsoG := {v : V // ∀ w, ¬ G.Adj v w}
    let IsoH := {q : Quotient (edgeSetoid e) // ∀ w, ¬ H.Adj q w}
    let emb : IsoG → IsoH := fun ⟨v, hv⟩ ↦ ⟨π v, fun w hadj ↦ by
      obtain ⟨_, a, b, hab, ha, _⟩ := contractEdge_adj_iff.mp hadj
      have hav : a = v := by
        rcases contractProj_eq_iff.mp ha with h | hp
        · exact h
        · exfalso; rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (hnot_iso_xy v hv).2 h2
          · exact (hnot_iso_xy v hv).1 h2
      exact hv b (hav ▸ hab)⟩
    have hemb_inj : Function.Injective emb := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦ by
      apply Subtype.ext
      rcases contractProj_eq_iff.mp (congrArg Subtype.val heq) with h | hp
      · exact h
      · exfalso; rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hnot_iso_xy v₁ hv₁).1 h1
        · exact (hnot_iso_xy v₁ hv₁).2 h1
    split_ifs with hiso_x
    · let qx : IsoH := ⟨π x, hiso_x⟩
      have hrange : Set.range emb = {q : IsoH | q ≠ qx} := by
        ext ⟨q, hq⟩
        constructor
        · rintro ⟨⟨v, hv⟩, heq⟩ hqx
          have h1 : π v = π x := (congrArg Subtype.val heq).trans (congrArg Subtype.val hqx)
          rcases (hπ_eq_x v).mp h1 with rfl | rfl
          · exact (hnot_iso_xy _ hv).1 rfl
          · exact (hnot_iso_xy _ hv).2 rfl
        · intro hne
          let v := q.exists_rep.choose
          have hvq : π v = q := q.exists_rep.choose_spec
          have hv_not : v ≠ x ∧ v ≠ y :=
            ⟨fun h ↦ hne (Subtype.ext (hvq.symm.trans (congrArg π h))),
             fun h ↦ hne (Subtype.ext (hvq.symm.trans ((congrArg π h).trans hπ_xy.symm)))⟩
          have hv_iso : ∀ w, ¬ G.Adj v w := fun w hvw ↦ by
            apply hq (π w)
            exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp (hvq.trans hp) with h | hp'
              · exact hvw.ne h
              · rcases Sym2.eq_iff.mp hp' with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hv_not.1 h1
                · exact hv_not.2 h1, v, w, hvw, hvq, rfl⟩
          exact ⟨⟨v, hv_iso⟩, Subtype.ext hvq⟩
      have hcard_r : Nat.card IsoG = Nat.card {q : IsoH | q ≠ qx} := by
        rw [← hrange]; exact (Nat.card_range_of_injective hemb_inj).symm
      have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ qx) (Set.toFinite _)
      rw [← Set.compl_eq_univ_sdiff] at h1
      rw [hcard_r]
      have heqS : ({q : IsoH | q ≠ qx} : Set IsoH) = ({qx}ᶜ : Set IsoH) := by ext z; simp
      rw [heqS]
      simpa [Set.ncard_def, Set.ncard_univ, ENat.card_eq_coe_natCard, ENat.toNat_natCast] using h1
    · rw [add_zero]
      have hemb_surj : Function.Surjective emb := fun ⟨q, hq⟩ ↦ by
        have hqx : q ≠ π x := fun h ↦ hiso_x (h ▸ hq)
        let v := q.exists_rep.choose
        have hvq : π v = q := q.exists_rep.choose_spec
        have hv_not : v ≠ x ∧ v ≠ y :=
          ⟨fun h ↦ hqx (hvq.symm.trans (congrArg π h)),
           fun h ↦ hqx (hvq.symm.trans ((congrArg π h).trans hπ_xy.symm))⟩
        have hv_iso : ∀ w, ¬ G.Adj v w := fun w hvw ↦ by
          apply hq (π w)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases contractProj_eq_iff.mp (hvq.trans hp) with h | hp'
            · exact hvw.ne h
            · rcases Sym2.eq_iff.mp hp' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hv_not.1 h1
              · exact hv_not.2 h1, v, w, hvw, hvq, rfl⟩
        exact ⟨⟨v, hv_iso⟩, Subtype.ext hvq⟩
      exact Nat.card_congr (Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩)
  have hF : R'.faceCount = R.faceCount := by
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    change permOrbitCount R'.facePerm + isoCount H = permOrbitCount R.facePerm + isoCount G
    have horb : permOrbitCount R'.facePerm =
        permOrbitCount (permSkipTwo R.facePerm d₀ d₀.symm) := by
      rw [← hfp_eq, permOrbitCount_congr]
    by_cases h2c : R.facePerm d₀ = d₀.symm ∧ R.facePerm d₀.symm = d₀
    · have hskip := permOrbitCount_permSkipTwo_of_twoCycle R.facePerm h2c
      have hiso_x : ∀ w, ¬ H.Adj (π x) w := h2c_iff.mp h2c
      split_ifs at hiso_eq
      omega
    · have hskip := permOrbitCount_permSkipTwo_of_not_twoCycle R.facePerm hface_ne1 hface_ne2 h2c
      have hnot_iso : ¬ ∀ w, ¬ H.Adj (π x) w := fun h ↦ h2c (h2c_iff.mpr h)
      split_ifs at hiso_eq
      omega
  have hPR' : R'.IsPlanarMap := by
    rw [isPlanarMap_iff]
    change (Nat.card (Quotient (edgeSetoid e)) : ℤ) - (Nat.card H.edgeSet : ℤ) +
      (R'.faceCount : ℤ) = 2 * (compCount H : ℤ)
    rw [hC, hF]
    have hPG' : (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
        2 * (compCount G : ℤ) := (isPlanarMap_iff R).mp hP
    omega
  refine ⟨R', hPR', fun d h1 h2 ↦ ?_⟩
  let d' : H.Dart := ⟨(π d.fst, π d.snd), hproj_adj d
    (fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h))
    (fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h))⟩
  have hed : eDart d' = ⟨d, fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h),
      fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h)⟩ := by
    apply eDart.symm.injective; rw [eDart.symm_apply_apply]; rfl
  have hrot_ne1 : R.rot d ≠ d₀ := fun h ↦
    h1.1 ((R.fst_rot d).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have hrot_ne2 : R.rot d ≠ d₀.symm := fun h ↦
    h1.2 ((R.fst_rot d).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have hτ_d : τ d = R.rot d := by
    change R.rot (Equiv.swap d₀ d₀.symm d) = R.rot d
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h))
      (fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h))]
  have hσ_d : (σ (eDart d')).1 = R.rot d := by
    rw [hed]
    exact (permSkipTwo_apply_of_ne τ d₀ d₀.symm
      (by rw [hτ_d]; exact ⟨hrot_ne1, hrot_ne2⟩)).trans hτ_d
  have hRd' : R'.rot d' = eDart.symm (σ (eDart d')) := by simp [R', Equiv.permCongr_apply]
  change (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd
  rw [hRd']
  exact ⟨by change π (σ (eDart d')).1.fst = π d.fst; rw [hσ_d, R.fst_rot],
    by change π (σ (eDart d')).1.snd = π (R.rot d).snd; rw [hσ_d]⟩

/-- **Planar Edge Contraction**: contracting any edge `s(x, y)` of a finite genus-0 planar map
`(G, R)` yields a genus-0 planar map `R'` on `G.contractEdge s(x, y)` whose cyclic rotation agrees
with `R` at every vertex `z ∉ {x, y}` not adjacent to `y`. -/
theorem exists_isPlanarMap_contractEdge [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {x y : V} (hxy : G.Adj x y) :
    ∃ R' : (G.contractEdge s(x, y)).RotationScheme,
      R'.IsPlanarMap ∧
      ∀ (d : G.Dart) (_h1 : d.fst ≠ x ∧ d.fst ≠ y) (_h2 : d.snd ≠ x ∧ d.snd ≠ y)
        (_hny : ¬ G.Adj y d.fst),
        let π := contractProj s(x, y)
        let d' : (G.contractEdge s(x, y)).Dart :=
          ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
            ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp hp with heq | hpair
              · exact d.adj.ne heq
              · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact _h1.1 rfl
                · exact _h1.2 rfl,
              d.fst, d.snd, d.adj, rfl, rfl⟩⟩
        (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd := by
  classical
  suffices hdel : ∀ (n : ℕ) (K : SimpleGraph V) (RK : K.RotationScheme),
      RK.IsPlanarMap → K.Adj x y → (K.neighborSet x ∩ K.neighborSet y).ncard = n →
      ∃ (K₀ : SimpleGraph V) (RK₀ : K₀.RotationScheme),
        RK₀.IsPlanarMap ∧ K₀.Adj x y ∧ K₀.neighborSet x ∩ K₀.neighborSet y = ∅ ∧
        K₀.contractEdge s(x, y) = K.contractEdge s(x, y) ∧
        (∀ z : V, z ≠ y → ¬ K.Adj y z → ∀ w : V, K₀.Adj z w ↔ K.Adj z w) ∧
        (∀ (d : K.Dart) (hd0 : K₀.Adj d.fst d.snd), d.fst ≠ y → ¬ K.Adj y d.fst →
          (RK₀.rot ⟨d.toProd, hd0⟩).snd = (RK.rot d).snd) by
    obtain ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq, hadj_eq, hrot_eq⟩ := hdel _ G R hP hxy rfl
    obtain ⟨R₀', hPR₀', hrot'⟩ := exists_isPlanarMap_contractEdge_of_disjoint_nbhd hPK₀ hxy₀ hdisj₀
    let iso : K₀.contractEdge s(x, y) ≃g G.contractEdge s(x, y) := isoOfEq hceq
    refine ⟨iso.mapRotationScheme R₀', (iso.isPlanarMap_mapRotationScheme).mpr hPR₀',
      fun d h1 h2 hny ↦ ?_⟩
    have hd0 : K₀.Adj d.fst d.snd := (hadj_eq d.fst h1.2 hny d.snd).mpr d.adj
    let d₀ : K₀.Dart := ⟨d.toProd, hd0⟩
    have hsp := hrot' d₀ h1 h2
    have hrot_snd : (RK₀.rot d₀).snd = (R.rot d).snd := hrot_eq d hd0 h1.2 hny
    refine ⟨?_, ?_⟩
    · change (R₀'.rot _).fst = _; exact hsp.1
    · change (R₀'.rot _).snd = _; exact hsp.2.trans (congrArg (contractProj s(x, y)) hrot_snd)
  intro n
  induction n with
  | zero =>
    intro K RK hPK hKxy hcard0
    refine ⟨K, RK, hPK, hKxy, ?_, rfl, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ rfl⟩
    exact (Set.ncard_eq_zero (Set.toFinite _)).mp hcard0
  | succ m ih =>
    intro K RK hPK hKxy hcard
    have hne : (K.neighborSet x ∩ K.neighborSet y).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨w, hxw, hyw⟩ := hne
    let d_yw : K.Dart := ⟨(y, w), hyw⟩
    let K1 := K.deleteEdges {d_yw.edge}
    let RK1 := RK.deleteEdgeDart d_yw
    have hPK1 : RK1.IsPlanarMap := (hPK.deleteEdgeDart d_yw).1
    have hK1xy : K1.Adj x y := by
      rw [deleteEdges_adj]
      refine ⟨hKxy, fun hmem ↦ ?_⟩
      simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at hmem
      rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hKxy.ne h1
      · exact hxw.ne h1
    have hsub_nb : K1.neighborSet x ∩ K1.neighborSet y =
        (K.neighborSet x ∩ K.neighborSet y) \ {w} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, K1, deleteEdges_adj, d_yw, Dart.edge]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨h2, hne2⟩⟩
        exact ⟨⟨h1, h2⟩, fun hzw ↦ hne2 (by subst hzw; rfl)⟩
      · rintro ⟨⟨h1, h2⟩, hzw⟩
        refine ⟨⟨h1, fun hp ↦ ?_⟩, ⟨h2, fun hp ↦ ?_⟩⟩
        · rcases Sym2.eq_iff.mp hp with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact hKxy.ne h3
          · exact hxw.ne h3
        · rcases Sym2.eq_iff.mp hp with ⟨_, h4⟩ | ⟨h3, _⟩
          · exact hzw h4
          · exact hyw.ne h3
    have hcard1 : (K1.neighborSet x ∩ K1.neighborSet y).ncard = m := by
      have hw_mem : w ∈ K.neighborSet x ∩ K.neighborSet y := ⟨hxw, hyw⟩
      have h1 := Set.ncard_sdiff_singleton_add_one hw_mem (Set.toFinite _)
      rw [← hsub_nb] at h1
      omega
    obtain ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq1, hadj1, hrot1⟩ := ih K1 RK1 hPK1 hK1xy hcard1
    have hceq : K1.contractEdge s(x, y) = K.contractEdge s(x, y) := by
      ext q₁ q₂
      simp only [contractEdge_adj_iff]
      constructor
      · rintro ⟨hne', a, b, hab, ha, hb⟩
        exact ⟨hne', a, b, hab.1, ha, hb⟩
      · rintro ⟨hne', a, b, hab, ha, hb⟩
        by_cases hdyw : s(a, b) = d_yw.edge
        · rcases Sym2.eq_iff.mp hdyw with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · change a = y at ha_eq; change b = w at hb_eq
            refine ⟨hne', x, w, deleteEdges_adj.mpr ⟨hxw, fun h ↦ ?_⟩, ?_, hb_eq ▸ hb⟩
            · simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at h
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hKxy.ne h1
              · exact hxw.ne h1
            · exact (contractProj_eq_iff.mpr (Or.inr rfl)).trans (ha_eq ▸ ha)
          · change a = w at ha_eq; change b = y at hb_eq
            refine ⟨hne', w, x, deleteEdges_adj.mpr ⟨hxw.symm, fun h ↦ ?_⟩, ha_eq ▸ ha, ?_⟩
            · simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at h
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hyw.ne h1.symm
              · exact hKxy.ne h2
            · exact (contractProj_eq_iff.mpr (Or.inr rfl)).trans (hb_eq ▸ hb)
        · exact ⟨hne', a, b, deleteEdges_adj.mpr ⟨hab, hdyw⟩, ha, hb⟩
    have hK1_adj : ∀ z : V, z ≠ y → ¬ K.Adj y z → ∀ u : V, K1.Adj z u ↔ K.Adj z u :=
      fun z hzy hny u ↦ by
        simp only [K1, deleteEdges_adj, Set.mem_singleton_iff, d_yw, Dart.edge,
          and_iff_left_iff_imp]
        intro _ hp
        rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hzy h1
        · exact hny (h1 ▸ hyw)
    refine ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq1.trans hceq, fun z hzy hny u ↦ ?_,
      fun d hd0 hzy hny ↦ ?_⟩
    · have hny1 : ¬ K1.Adj y z := fun h ↦ hny h.1
      exact (hadj1 z hzy hny1 u).trans (hK1_adj z hzy hny u)
    · have hny1 : ¬ K1.Adj y d.fst := fun h ↦ hny h.1
      have hd1 : K1.Adj d.fst d.snd := (hK1_adj d.fst hzy hny d.snd).mpr d.adj
      have h1 := hrot1 ⟨d.toProd, hd1⟩ hd0 hzy hny1
      have hfw : d.fst ≠ w := fun h ↦ hny (h ▸ hyw)
      have hrot_k1 : (RK1.rot ⟨d.toProd, hd1⟩).snd = (RK.rot d).snd := by
        change (Equiv.swap d_yw.symm (RK.rot d_yw.symm)
          (Equiv.swap d_yw (RK.rot d_yw) (RK.rot d))).snd = (RK.rot d).snd
        have hne1 : RK.rot d ≠ d_yw := fun h ↦
          hzy ((RK.fst_rot d).symm.trans (congrArg (fun z : K.Dart ↦ z.fst) h))
        have hne2 : RK.rot d ≠ RK.rot d_yw := fun h ↦
          hzy ((RK.fst_rot d).symm.trans
            ((congrArg (fun z : K.Dart ↦ z.fst) h).trans (RK.fst_rot d_yw)))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have hne3 : RK.rot d ≠ d_yw.symm := fun h ↦
          hfw ((RK.fst_rot d).symm.trans (congrArg (fun z : K.Dart ↦ z.fst) h))
        have hne4 : RK.rot d ≠ RK.rot d_yw.symm := fun h ↦
          hfw ((RK.fst_rot d).symm.trans
            ((congrArg (fun z : K.Dart ↦ z.fst) h).trans (RK.fst_rot d_yw.symm)))
        rw [Equiv.swap_apply_of_ne_of_ne hne3 hne4]
      exact h1.trans hrot_k1

end FinitePlanarContraction

end SimpleGraph
end
end Unit49

section Unit50
-- PlaneEuler433.CanonicalContract
namespace SimpleGraph
variable {V : Type*}


@[simp] lemma Iso.mapRotationScheme_rot_apply {G : SimpleGraph V} {W : Type*} {H : SimpleGraph W}
    (e : G ≃g H) (R : G.RotationScheme) (d : G.Dart) :
    (e.mapRotationScheme R).rot (e.dartEquiv d) = e.dartEquiv (R.rot d) := by
  change (e.dartEquiv.permCongr R.rot) (e.dartEquiv d) = e.dartEquiv (R.rot d)
  rw [Equiv.permCongr_apply, e.dartEquiv.symm_apply_apply]

/-! ### 1. Finite Planar Quotient Contraction -/

section FinitePlanarQuotient

universe u₁ u₂

/-- **Finite Planar Quotient Contraction**: if `(H₂, R₂)` is a finite genus-0 planar map and
`φ : V₂ → V₁` is a surjection onto a finite graph `H₁` with connected fibers inducing `H₁`'s
adjacency, then there is a genus-0 planar map `R₁` on `H₁` agreeing with `R₂` at every vertex
`x ∈ S` whose closed neighborhood has singleton `φ`-fibers. -/
theorem exists_isPlanarMap_contractPartition {V₁ : Type u₁} {V₂ : Type u₂}
    [Finite V₂]
    {H₂ : SimpleGraph V₂} {R₂ : H₂.RotationScheme} (hP₂ : R₂.IsPlanarMap)
    (H₁ : SimpleGraph V₁) (φ : V₂ → V₁) (hsurj : Function.Surjective φ)
    (hfib : ∀ y : V₁, (H₂.induce (φ ⁻¹' {y})).Connected)
    (hadj : ∀ y₁ y₂ : V₁,
      H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ u v : V₂, φ u = y₁ ∧ φ v = y₂ ∧ H₂.Adj u v)
    (S : Set V₂)
    (hsing : ∀ x ∈ S, (∀ u : V₂, φ u = φ x → u = x) ∧
      ∀ w : V₂, H₂.Adj x w → ∀ u : V₂, φ u = φ w → u = w) :
    ∃ R₁ : H₁.RotationScheme, R₁.IsPlanarMap ∧
      ∀ (d : H₂.Dart) (hx : d.fst ∈ S),
        let d₁ : H₁.Dart := ⟨(φ d.fst, φ d.snd), (hadj _ _).mpr
          ⟨fun h ↦ d.adj.ne ((hsing d.fst hx).1 d.snd h.symm).symm,
            d.fst, d.snd, rfl, rfl, d.adj⟩⟩
        (R₁.rot d₁).fst = φ d.fst ∧ (R₁.rot d₁).snd = φ (R₂.rot d).snd := by
  classical
  suffices hind : ∀ (n : ℕ) (W : Type u₂) [Finite W] (K : SimpleGraph W) (RK : K.RotationScheme),
      RK.IsPlanarMap → Nat.card W = n →
      ∀ (ψ : W → V₁), Function.Surjective ψ →
      (∀ y : V₁, (K.induce (ψ ⁻¹' {y})).Connected) →
      ∀ (hψ_adj : ∀ y₁ y₂ : V₁,
        H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ u v : W, ψ u = y₁ ∧ ψ v = y₂ ∧ K.Adj u v),
      ∀ (T : Set W)
      (hT : ∀ x ∈ T, (∀ u : W, ψ u = ψ x → u = x) ∧
        ∀ w : W, K.Adj x w → ∀ u : W, ψ u = ψ w → u = w),
      ∃ R₁ : H₁.RotationScheme, R₁.IsPlanarMap ∧
        ∀ (d : K.Dart) (hx : d.fst ∈ T),
          let d₁ : H₁.Dart := ⟨(ψ d.fst, ψ d.snd), (hψ_adj _ _).mpr
            ⟨fun h ↦ d.adj.ne ((hT d.fst hx).1 d.snd h.symm).symm,
              d.fst, d.snd, rfl, rfl, d.adj⟩⟩
          (R₁.rot d₁).fst = ψ d.fst ∧ (R₁.rot d₁).snd = ψ (RK.rot d).snd by
    exact hind (Nat.card V₂) V₂ H₂ R₂ hP₂ rfl φ hsurj hfib hadj S hsing
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ K RK hPK hcard ψ hψ_surj hψ_fib hψ_adj T hT
    by_cases hinj : Function.Injective ψ
    · -- `ψ` is a graph isomorphism `K ≃g H₁`.
      let eEquiv : W ≃ V₁ := Equiv.ofBijective ψ ⟨hinj, hψ_surj⟩
      let iso : K ≃g H₁ :=
        { toEquiv := eEquiv
          map_rel_iff' := fun {a b} ↦ by
            change H₁.Adj (ψ a) (ψ b) ↔ K.Adj a b
            rw [hψ_adj]
            constructor
            · rintro ⟨_, u, v, hu, hv, huv⟩
              rw [← hinj hu, ← hinj hv]; exact huv
            · intro hab
              exact ⟨fun h ↦ hab.ne (hinj h), a, b, rfl, rfl, hab⟩ }
      refine ⟨iso.mapRotationScheme RK, (iso.isPlanarMap_mapRotationScheme).mpr hPK,
        fun d hx ↦ ?_⟩
      refine ⟨?_, ?_⟩
      · change (iso.mapRotationScheme RK |>.rot (iso.dartEquiv d)).fst = ψ d.fst
        rw [Iso.mapRotationScheme_rot_apply]
        change ψ (RK.rot d).fst = ψ d.fst
        rw [RK.fst_rot]
      · change (iso.mapRotationScheme RK |>.rot (iso.dartEquiv d)).snd = ψ (RK.rot d).snd
        rw [Iso.mapRotationScheme_rot_apply]; rfl
    · -- Find an edge `K.Adj a b` inside a non-singleton fiber `ψ ⁻¹' {y₀}`.
      have hex_edge : ∃ a b : W, K.Adj a b ∧ ψ a = ψ b := by
        have hnot : ∃ u v : W, u ≠ v ∧ ψ u = ψ v := by
          by_contra h; push Not at h
          exact hinj fun u v huv ↦ by by_contra hne; exact h u v hne huv
        obtain ⟨u, v, huv, hψuv⟩ := hnot
        let y₀ := ψ u
        obtain ⟨p⟩ := hψ_fib y₀ ⟨u, rfl⟩ ⟨v, hψuv.symm⟩
        cases p with
        | nil => exact (huv rfl).elim
        | @cons _ b _ hab _ => exact ⟨u, b.1, hab, b.2.symm⟩
      obtain ⟨a, b, hab, hψab⟩ := hex_edge
      obtain ⟨R', hPR', hrot'⟩ := exists_isPlanarMap_contractEdge hPK hab
      let e := s(a, b)
      let π := contractProj e
      let K' := K.contractEdge e
      -- Factor `ψ` through `π`.
      let ψ' : Quotient (edgeSetoid e) → V₁ := Quotient.lift ψ fun u v hrel ↦ by
        rcases hrel with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hψab
          · exact hψab.symm
      have hψ'_comp : ∀ u : W, ψ' (π u) = ψ u := fun _ ↦ rfl
      have hψ'_surj : Function.Surjective ψ' := fun y ↦ by
        obtain ⟨u, rfl⟩ := hψ_surj y; exact ⟨π u, rfl⟩
      have hψ'_fib : ∀ y : V₁, (K'.induce (ψ' ⁻¹' {y})).Connected := by
        intro y
        obtain ⟨⟨u₀, hu₀⟩⟩ := (hψ_fib y).nonempty
        refine { preconnected := fun p q ↦ ?_, nonempty := ⟨⟨π u₀, hu₀⟩⟩ }
        obtain ⟨u, hu⟩ := Quotient.exists_rep p.1
        obtain ⟨v, hv⟩ := Quotient.exists_rep q.1
        have huy : ψ u = y := by change ψ' ⟦u⟧ = y; rw [hu]; exact p.2
        have hvy : ψ v = y := by change ψ' ⟦v⟧ = y; rw [hv]; exact q.2
        obtain ⟨w⟩ := hψ_fib y ⟨u, huy⟩ ⟨v, hvy⟩
        have lift_fib : ∀ {x z : (ψ ⁻¹' {y} : Set W)} (r : (K.induce (ψ ⁻¹' {y})).Walk x z),
            (K'.induce (ψ' ⁻¹' {y})).Reachable ⟨π x.1, x.2⟩ ⟨π z.1, z.2⟩ := by
          intro x z r
          induction r with
          | nil => exact Reachable.rfl
          | @cons c d f hcd s ih =>
            by_cases hπcd : π c.1 = π d.1
            · have hsub : (⟨π c.1, c.2⟩ : (ψ' ⁻¹' {y} : Set _)) = ⟨π d.1, d.2⟩ :=
                Subtype.ext hπcd
              rwa [hsub]
            · have hadj' : (K'.induce (ψ' ⁻¹' {y})).Adj ⟨π c.1, c.2⟩ ⟨π d.1, d.2⟩ :=
                contractEdge_adj_iff.mpr ⟨hπcd, c.1, d.1, hcd, rfl, rfl⟩
              exact hadj'.reachable.trans ih
        have hr := lift_fib w
        have hp_eq : (⟨π u, huy⟩ : (ψ' ⁻¹' {y} : Set _)) = p := Subtype.ext hu
        have hq_eq : (⟨π v, hvy⟩ : (ψ' ⁻¹' {y} : Set _)) = q := Subtype.ext hv
        rwa [hp_eq, hq_eq] at hr
      have hψ'_adj : ∀ y₁ y₂ : V₁,
          H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ p q : Quotient (edgeSetoid e),
            ψ' p = y₁ ∧ ψ' q = y₂ ∧ K'.Adj p q := by
        intro y₁ y₂
        rw [hψ_adj]
        constructor
        · rintro ⟨hne, u, v, hu, hv, huv⟩
          refine ⟨hne, π u, π v, hu, hv, contractEdge_adj_iff.mpr
            ⟨fun h ↦ hne (hu.symm.trans ((congrArg ψ' h).trans hv)), u, v, huv, rfl, rfl⟩⟩
        · rintro ⟨hne, p, q, hp, hq, hpq⟩
          obtain ⟨_, u, v, huv, hu, hv⟩ := contractEdge_adj_iff.mp hpq
          exact ⟨hne, u, v, (hψ'_comp u).symm.trans ((congrArg ψ' hu).trans hp),
            (hψ'_comp v).symm.trans ((congrArg ψ' hv).trans hq), huv⟩
      -- `T' := π '' T` preserves singleton fibers of closed neighborhoods.
      let T' : Set (Quotient (edgeSetoid e)) := π '' T
      have hnot_ab : ∀ x ∈ T, (x ≠ a ∧ x ≠ b) ∧ ∀ w : W, K.Adj x w → w ≠ a ∧ w ≠ b := by
        intro x hx
        refine ⟨⟨fun hxa ↦ hab.ne (hxa ▸ (hT x hx).1 b (hxa ▸ hψab.symm)).symm,
          fun hxb ↦ hab.ne (hxb ▸ (hT x hx).1 a (hxb ▸ hψab))⟩, fun w hxw ↦ ?_⟩
        exact ⟨fun hwa ↦ hab.ne (hwa ▸ (hT x hx).2 w hxw b (hwa ▸ hψab.symm)).symm,
          fun hwb ↦ hab.ne (hwb ▸ (hT x hx).2 w hxw a (hwb ▸ hψab))⟩
      have hT' : ∀ p ∈ T', (∀ q, ψ' q = ψ' p → q = p) ∧
          ∀ q, K'.Adj p q → ∀ r, ψ' r = ψ' q → r = q := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨fun q hq ↦ ?_, fun q hxq r hr ↦ ?_⟩
        · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
          exact congrArg π ((hT x hx).1 u hq)
        · obtain ⟨_, u, v, huv, hu, hv⟩ := contractEdge_adj_iff.mp hxq
          have hux : u = x := by
            rcases contractProj_eq_iff.mp hu with h | hpair
            · exact h
            · rcases Sym2.eq_iff.mp hpair with ⟨_, hxb⟩ | ⟨_, hxa⟩
              · exact ((hnot_ab x hx).1.2 hxb).elim
              · exact ((hnot_ab x hx).1.1 hxa).elim
          subst hux
          obtain ⟨w, rfl⟩ := Quotient.exists_rep r
          have hvw : w = v := (hT u hx).2 v huv w (by
            change ψ' ⟦w⟧ = ψ' (π v); rw [hr, ← hv])
          change π w = q; rw [hvw]; exact hv
      have hcard_lt : Nat.card (Quotient (edgeSetoid e)) < n := by
        have hsurj_π : Function.Surjective π := Quotient.exists_rep
        have h_ne : a ≠ b := hab.ne
        have hπab : π a = π b := contractProj_eq_iff.mpr (Or.inr rfl)
        let _ : Fintype W := Fintype.ofFinite W
        let _ : Fintype (Quotient (edgeSetoid e)) := Fintype.ofFinite _
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hle : Fintype.card (Quotient (edgeSetoid e)) ≤ Fintype.card {x : W // x ≠ b} := by
          have hsurj' : Function.Surjective (fun x : {x : W // x ≠ b} ↦ π x.1) := by
            intro q
            obtain ⟨u, rfl⟩ := hsurj_π q
            by_cases hub : u = b
            · exact ⟨⟨a, h_ne⟩, hub ▸ hπab⟩
            · exact ⟨⟨u, hub⟩, rfl⟩
          exact Fintype.card_le_of_surjective _ hsurj'
        have hlt : Fintype.card {x : W // x ≠ b} < Fintype.card W := by
          have hcard1 : Fintype.card {x : W // x = b} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hcard1]
          exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨b⟩) (by omega)
        exact lt_of_le_of_lt hle hlt
      obtain ⟨R₁, hPR₁, hrot₁⟩ :=
        ih (Nat.card (Quotient (edgeSetoid e))) hcard_lt (Quotient (edgeSetoid e)) K' R' hPR' rfl
          ψ' hψ'_surj hψ'_fib hψ'_adj T' hT'
      refine ⟨R₁, hPR₁, fun d hx ↦ ?_⟩
      have h1 := (hnot_ab d.fst hx).1
      have h2 := (hnot_ab d.fst hx).2 d.snd d.adj
      have hnb : ¬ K.Adj b d.fst := fun hbd ↦ (hnot_ab d.fst hx).2 b hbd.symm |>.2 rfl
      have hstep1 := hrot' d h1 h2 hnb
      let d' : K'.Dart := ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
        ⟨fun hp ↦ by
          rcases contractProj_eq_iff.mp hp with heq | hpair
          · exact d.adj.ne heq
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact h1.1 rfl
            · exact h1.2 rfl,
          d.fst, d.snd, d.adj, rfl, rfl⟩⟩
      have hstep2 := hrot₁ d' ⟨d.fst, hx, rfl⟩
      refine ⟨hstep2.1, ?_⟩
      exact hstep2.2.trans (congrArg ψ' hstep1.2)


end FinitePlanarQuotient
end SimpleGraph
end Unit50

section Unit51
-- PlaneEuler433.PlanarInduce
namespace SimpleGraph
variable {V W : Type*}


/-- Restricting a finite genus-0 planar map to a vertex subset `U` when all vertices outside `U`
are isolated preserves `RotationScheme.IsPlanarMap`. -/
lemma exists_isPlanarMap_induce_of_isolated_compl [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {U : Set V}
    (hiso : ∀ v ∉ U, ∀ w : V, ¬ G.Adj v w) :
    ∃ RU : (G.induce U).RotationScheme, RU.IsPlanarMap := by
  classical
  let eD : (G.induce U).Dart ≃ G.Dart :=
    { toFun := fun d ↦ ⟨(d.fst.1, d.snd.1), d.adj⟩
      invFun := fun d ↦
        have h1 : d.fst ∈ U := by by_contra h; exact hiso d.fst h d.snd d.adj
        have h2 : d.snd ∈ U := by by_contra h; exact hiso d.snd h d.fst d.adj.symm
        ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ rfl
      right_inv := fun d ↦ Dart.ext _ _ rfl }
  let RU : (G.induce U).RotationScheme :=
    { rot := eD.symm.permCongr R.rot
      fst_rot := fun d ↦ Subtype.ext (R.fst_rot (eD d))
      sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
        obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq (d₁ := eD d₁) (d₂ := eD d₂)
          (congrArg Subtype.val hfst)
        refine ⟨k, ?_⟩
        let φ : Equiv.Perm G.Dart →* Equiv.Perm (G.induce U).Dart :=
          ⟨⟨eD.symm.permCongr, Equiv.ext fun d ↦ by simp [Equiv.permCongr_apply]⟩,
            fun σ τ ↦ Equiv.ext fun d ↦ by simp [Equiv.permCongr_apply]⟩
        have hz : (eD.symm.permCongr R.rot) ^ k = eD.symm.permCongr (R.rot ^ k) :=
          (map_zpow φ R.rot k).symm
        rw [hz, Equiv.permCongr_apply]
        simp only [Equiv.symm_symm]
        rw [hk, eD.symm_apply_apply] }
  have hfp_eq : RU.facePerm = eD.symm.permCongr R.facePerm :=
    Equiv.ext fun d ↦ Dart.ext _ _ rfl
  have horb : permOrbitCount RU.facePerm = permOrbitCount R.facePerm := by
    rw [hfp_eq, permOrbitCount_congr]
  -- Biject `edgeSet`, `isoCount`, `compCount`, and vertices!
  have hmemU : ∀ (e : G.edgeSet) (x : V), x ∈ e.1 → x ∈ U := by
    rintro ⟨e, he⟩ x hx
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · by_contra h; exact hiso x h b he
      · by_contra h; exact hiso x h a he.symm
  have hE : Nat.card (G.induce U).edgeSet = Nat.card G.edgeSet := by
    refine Nat.card_congr
      { toFun := fun e ↦ ⟨Sym2.map Subtype.val e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a b => exact he⟩
        invFun := fun e ↦ ⟨e.1.pmap (fun x hx ↦ ⟨x, hx⟩) (hmemU e), by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a b => exact he⟩
        left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
          induction e using Sym2.ind with | _ a b => rfl)
        right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
          induction e using Sym2.ind with | _ a b => rfl) }
  have hV : Nat.card V = Nat.card U + Nat.card (Uᶜ : Set V) :=
    (Nat.card_congr (Equiv.Set.sumCompl U)).symm.trans Nat.card_sum
  have hiso_eq : isoCount G = isoCount (G.induce U) + Nat.card (Uᶜ : Set V) := by
    have heqv : {v : V // ∀ w, ¬ G.Adj v w} ≃
        {u : U // ∀ w : U, ¬ (G.induce U).Adj u w} ⊕ (Uᶜ : Set V) :=
      { toFun := fun v ↦
          if hv : v.1 ∈ U then Sum.inl ⟨⟨v.1, hv⟩, fun w ↦ v.2 w.1⟩
          else Sum.inr ⟨v.1, hv⟩
        invFun := fun s ↦ match s with
          | .inl u => ⟨u.1.1, fun w hadj ↦
              have hw : w ∈ U := by by_contra h; exact hiso w h u.1.1 hadj.symm
              u.2 ⟨w, hw⟩ hadj⟩
          | .inr v => ⟨v.1, hiso v.1 v.2⟩
        left_inv := fun v ↦ by
          by_cases hv : v.1 ∈ U <;> simp [hv]
        right_inv := fun s ↦ by
          cases s with
          | inl u => simp [u.1.2]
          | inr v =>
            have hv : v.1 ∉ U := v.2
            simp [hv] }
    exact (Nat.card_congr heqv).trans Nat.card_sum
  have hcomp_eq : compCount G = compCount (G.induce U) + Nat.card (Uᶜ : Set V) := by
    let toF : V → (G.induce U).ConnectedComponent ⊕ (Uᶜ : Set V) := fun v ↦
      if hv : v ∈ U then Sum.inl ((G.induce U).connectedComponentMk ⟨v, hv⟩)
      else Sum.inr ⟨v, hv⟩
    have htoF_adj : ∀ {v w : V}, G.Adj v w → toF v = toF w := fun {v w} hvw ↦ by
      have hv : v ∈ U := by by_contra h; exact hiso v h w hvw
      have hw : w ∈ U := by by_contra h; exact hiso w h v hvw.symm
      dsimp only [toF]
      simp only [hv, hw, ↓reduceDIte]
      exact congrArg Sum.inl (ConnectedComponent.sound
        (show (G.induce U).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable)
    have htoF_walk : ∀ {v w : V} (p : G.Walk v w), toF v = toF w := by
      intro v w p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (htoF_adj h).trans ih
    have heqv : G.ConnectedComponent ≃ (G.induce U).ConnectedComponent ⊕ (Uᶜ : Set V) :=
      { toFun := ConnectedComponent.lift toF (fun _ _ p _ ↦ htoF_walk p)
        invFun := fun s ↦ match s with
          | .inl C => ConnectedComponent.lift (fun u : U ↦ G.connectedComponentMk u.1)
              (fun _ _ p _ ↦ ConnectedComponent.sound
                (p.map (Embedding.induce U).toHom).reachable) C
          | .inr v => G.connectedComponentMk v.1
        left_inv := fun C ↦ by
          induction C using ConnectedComponent.ind with
          | h v =>
            dsimp only
            rw [ConnectedComponent.lift_mk]
            dsimp only [toF]
            by_cases hv : v ∈ U
            · simp only [hv, ↓reduceDIte, ConnectedComponent.lift_mk]
            · simp only [hv, ↓reduceDIte]
        right_inv := fun s ↦ by
          cases s with
          | inl C =>
            induction C using ConnectedComponent.ind with
            | h u =>
              dsimp only
              rw [ConnectedComponent.lift_mk, ConnectedComponent.lift_mk]
              dsimp only [toF]
              simp only [u.2, ↓reduceDIte]
          | inr v =>
            dsimp only
            rw [ConnectedComponent.lift_mk]
            dsimp only [toF]
            have hv : v.1 ∉ U := v.2
            simp only [hv, ↓reduceDIte] }
    exact (Nat.card_congr heqv).trans Nat.card_sum
  refine ⟨RU, ?_⟩
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) +
      ((permOrbitCount R.facePerm : ℤ) + (isoCount G : ℤ)) = 2 * (compCount G : ℤ) at hP
  change (Nat.card U : ℤ) - (Nat.card (G.induce U).edgeSet : ℤ) +
      ((permOrbitCount RU.facePerm : ℤ) + (isoCount (G.induce U) : ℤ)) =
      2 * (compCount (G.induce U) : ℤ)
  rw [horb, hE] at ⊢
  omega

end SimpleGraph
end Unit51

section Unit52
-- PlaneEuler433.FaceBound
namespace SimpleGraph.RotationScheme
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)
def q (d : G.Dart) : R.Face := Quotient.mk _ d
lemma q_step (d : G.Dart) : R.q (R.facePerm d) = R.q d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

lemma fixed_unique (d e : G.Dart) (h : R.rot d = d) (he : d.fst = e.fst) :
    d = e := (R.sameCycle_of_fst_eq he).eq_of_left h

lemma short_inj (d e : G.Dart) (h : R.facePerm (R.facePerm d) = d)
    (hc : G.Reachable d.fst e.fst) : R.q d = R.q e := by
  have hs : R.facePerm d = d.symm := by
    apply Dart.toProd_injective
    apply Prod.ext
    · exact R.fst_facePerm d
    · exact (R.fst_facePerm (R.facePerm d)).symm.trans (congrArg (fun d : G.Dart => d.fst) h)
  rw [hs] at h
  have h1 : R.rot d = d := by simpa using h
  have h2 : R.rot d.symm = d.symm := hs
  have walk : ∀ {x y}, G.Walk x y → (x = d.fst ∨ x = d.snd) → y = d.fst ∨ y = d.snd := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      let t : G.Dart := ⟨(a,b),hab⟩
      rcases ha with h' | h'
      · exact Or.inr (congrArg (fun d : G.Dart => d.snd) (R.fixed_unique d t h1 h'.symm)).symm
      · exact Or.inl (congrArg (fun d : G.Dart => d.snd) (R.fixed_unique d.symm t h2 h'.symm)).symm
  obtain ⟨p⟩ := hc
  rcases walk p (Or.inl rfl) with hx | hx
  · exact congrArg R.q (R.fixed_unique d e h1 hx.symm)
  · exact (R.q_step d).symm.trans (congrArg R.q (hs.trans (R.fixed_unique d.symm e h2 hx.symm)))

variable [Fintype V]
def fiber (t : R.Face) : Finset G.Dart := univ.filter fun d => R.q d = t

lemma short_fixed (t : R.Face) (h : (R.fiber t).card < 3) :
    R.facePerm (R.facePerm t.out) = t.out := by
  classical
  let d := t.out
  let f := R.facePerm
  have hn (e : G.Dart) : f e ≠ e := fun he =>
    e.fst_ne_snd ((congrArg (fun d : G.Dart => d.fst) he).symm.trans (R.fst_facePerm e))
  by_contra hf
  have hsub : ({d, f d, f (f d)} : Finset G.Dart) ⊆ R.fiber t := by
    have hd : R.q d = t := Quotient.out_eq t
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [fiber, mem_filter, mem_univ, true_and, f, q_step, hd]
  have he : ({d, f d, f (f d)} : Finset G.Dart).card = 3 := by
    simp [(hn d).symm, (hn (f d)).symm, show d ≠ f (f d) from Ne.symm hf]
  exact (not_le.mpr h) (he ▸ card_le_card hsub)

lemma short_le : Nat.card {t : R.Face // (R.fiber t).card < 3} ≤ compCount G := by
  apply Nat.card_le_card_of_injective (fun t => G.connectedComponentMk t.val.out.fst)
  intro t u h
  apply Subtype.ext
  have he := R.short_inj t.val.out u.val.out (R.short_fixed _ t.property) (ConnectedComponent.exact h)
  exact (Quotient.out_eq t.val).symm.trans (he.trans (Quotient.out_eq u.val))

lemma iso_le (H : SimpleGraph V) : isoCount H ≤ compCount H := by
  apply Nat.card_le_card_of_injective (fun t => H.connectedComponentMk t.val)
  intro t u h
  obtain ⟨p⟩ := ConnectedComponent.exact h
  apply Subtype.ext
  have hh : ∀ {x y}, H.Walk x y → (∀ z, ¬H.Adj x z) → x = y := by
    intro x y p hx
    cases p with
    | nil => rfl
    | cons h _ => exact (hx _ h).elim
  exact hh p t.property

theorem edge_bound (hp : R.IsPlanarMap) : G.edgeSet.ncard ≤ 3 * Fintype.card V := by
  classical
  let : Fintype R.Face := Fintype.ofFinite _
  let B := fun t : R.Face => (R.fiber t).card < 3
  have hf : Fintype.card G.Dart = ∑ t, (R.fiber t).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := R.q) (fun _ _ => mem_univ _)
  have hc : 3 * Fintype.card R.Face ≤ Fintype.card G.Dart + 3 * Fintype.card {t // B t} := by
    have h : (∑ _t : R.Face, 3 : ℕ) ≤ ∑ t, ((R.fiber t).card + if B t then 3 else 0) := by
      apply sum_le_sum
      intro t _
      dsimp only [B]
      split <;> omega
    rw [sum_add_distrib, ← hf, ← sum_filter] at h
    rw [Fintype.card_subtype]
    simpa [sum_const, mul_comm] using h
  have hs := R.short_le
  change Nat.card {t // B t} ≤ _ at hs
  rw [Nat.card_eq_fintype_card] at hs
  have hi := iso_le G
  have he : Nat.card G.edgeSet = G.edgeSet.ncard := by rw [Nat.card_coe_set_eq]
  have hd : Fintype.card G.Dart = 2 * G.edgeSet.ncard := by
    rw [G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  unfold IsPlanarMap eulerChar faceCount at hp
  have ho : permOrbitCount R.facePerm = Fintype.card R.Face := Nat.card_eq_fintype_card
  rw [ho, Nat.card_eq_fintype_card (α := V), he] at hp
  omega


end
end SimpleGraph.RotationScheme
end Unit52

section Unit53
-- PlaneEuler433.MinorBranch
namespace SimpleGraph
variable {V W : Type*}

theorem RotationScheme.IsPlanarMap.exists_of_branchSets [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {R : G.RotationScheme} (hP : R.IsPlanarMap)
    (B : W → Set V)
    (hBne : ∀ w, (B w).Nonempty)
    (hBconn : ∀ w, (G.induce (B w)).Connected)
    (hBdisj : ∀ {w₁ w₂}, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂))
    (hBadj : ∀ {w₁ w₂}, H.Adj w₁ w₂ →
      ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v) :
    ∃ RH : H.RotationScheme, RH.IsPlanarMap := by
  classical
  let U : Set V := ⋃ w : W, B w
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ u ∈ U ∧ v ∈ U ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩ }
  have hle : G' ≤ G := fun _ _ h ↦ h.2.2
  obtain ⟨R', hPR'⟩ := hP.exists_of_le hle
  obtain ⟨RU, hPRU⟩ := exists_isPlanarMap_induce_of_isolated_compl hPR' (U := U)
    (fun v hv _ hadj ↦ hv hadj.1)
  have huniq : ∀ u : U, ∃! w : W, u.1 ∈ B w := fun u ↦ by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp u.2
    exact ⟨w, hw, fun w' hw' ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) hw' hw⟩
  let φ : U → W := fun u ↦ (huniq u).choose
  have hφ_mem : ∀ u : U, u.1 ∈ B (φ u) := fun u ↦ (huniq u).choose_spec.1
  have hφ_eq : ∀ (u : U) (w : W), u.1 ∈ B w → φ u = w := fun u w hw ↦
    ((huniq u).choose_spec.2 w hw).symm
  have hφ_surj : Function.Surjective φ := fun w ↦ by
    obtain ⟨v, hv⟩ := hBne w
    exact ⟨⟨v, Set.mem_iUnion.mpr ⟨w, hv⟩⟩, hφ_eq _ w hv⟩
  have hφ_fib : ∀ w : W, ((G'.induce U).induce (φ ⁻¹' {w})).Connected := by
    intro w
    obtain ⟨v₀, hv₀⟩ := hBne w
    have hpre : ∀ u : U, φ u = w ↔ u.1 ∈ B w := fun u ↦
      ⟨fun h ↦ h ▸ hφ_mem u, hφ_eq u w⟩
    let iso : (G'.induce U).induce (φ ⁻¹' {w}) ≃g G.induce (B w) :=
      { toFun := fun x ↦ ⟨x.1.1, (hpre x.1).mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, Set.mem_iUnion.mpr ⟨w, y.2⟩⟩, (hpre _).mpr y.2⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun y ↦ Subtype.ext rfl
        map_rel_iff' := fun {a b} ↦
          ⟨fun h ↦ ⟨a.1.2, b.1.2, h⟩, fun h ↦ h.2.2⟩ }
    exact { preconnected := fun x y ↦ by
              have hr := (hBconn w (iso x) (iso y)).map iso.symm.toHom
              change ((G'.induce U).induce (φ ⁻¹' {w})).Reachable (iso.symm (iso x))
                (iso.symm (iso y)) at hr
              rwa [iso.symm_apply_apply, iso.symm_apply_apply] at hr
            nonempty := ⟨iso.symm ⟨v₀, hv₀⟩⟩ }
  let H' : SimpleGraph W :=
    { Adj := fun w₁ w₂ ↦ w₁ ≠ w₂ ∧ ∃ u v : U, φ u = w₁ ∧ φ v = w₂ ∧ (G'.induce U).Adj u v
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  obtain ⟨RH', hPRH', _⟩ := exists_isPlanarMap_contractPartition hPRU H' φ hφ_surj hφ_fib
    (fun _ _ ↦ Iff.rfl) ∅ (by simp)
  have hH_le : H ≤ H' := fun w₁ w₂ hadj ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := hBadj hadj
    exact ⟨hadj.ne, ⟨u, Set.mem_iUnion.mpr ⟨w₁, hu⟩⟩, ⟨v, Set.mem_iUnion.mpr ⟨w₂, hv⟩⟩,
      hφ_eq _ w₁ hu, hφ_eq _ w₂ hv,
      ⟨Set.mem_iUnion.mpr ⟨w₁, hu⟩, Set.mem_iUnion.mpr ⟨w₂, hv⟩, huv⟩⟩
  exact hPRH'.exists_of_le hH_le

/-- Branch-set graph minors of planar maps obey a uniform edge bound. -/
theorem RotationScheme.IsPlanarMap.branchSet_edge_bound [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {R : G.RotationScheme}
    (hP : R.IsPlanarMap) (B : W → Set V)
    (hBne : ∀ w, (B w).Nonempty)
    (hBconn : ∀ w, (G.induce (B w)).Connected)
    (hBdisj : ∀ {w₁ w₂}, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂))
    (hBadj : ∀ {w₁ w₂}, H.Adj w₁ w₂ →
      ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v) :
    H.edgeSet.ncard ≤ 3 * Nat.card W := by
  classical
  obtain ⟨RH, hRH⟩ := hP.exists_of_branchSets B hBne hBconn hBdisj hBadj
  letI : Fintype W := Fintype.ofFinite W
  simpa only [Nat.card_eq_fintype_card] using RH.edge_bound hRH

end SimpleGraph
end Unit53

section Unit54
-- PlaneEuler433.StraightLineRotation
/- Adapted for Lean 4.33.1 from formal-papers/PaperLib/Combinatorics/PlanarIncidence/StraightLineRotation.lean lines 1–572 (Apache-2.0). Trimmed unrelated results, redirected imports and switched to non-module layout. -/





/-!
# Straight-Line Planar Drawings and Geometric Counterclockwise Rotation Schemes

This module defines straight-line planar drawings of simple graphs in the complex plane `ℂ`,
constructs the canonical counterclockwise angular `RotationScheme` induced by a straight-line
planar drawing of a finite graph, and establishes its cyclic angular characterization,
edge-deletion compatibility, and degree-4 crossing alternation under standard Lean axioms.

## Main definitions

* `SimpleGraph.IsStraightLinePlanarDrawing`: a drawing `pos : V → ℂ` of `G` with injective
  vertex positions, no vertex in the open segment of any edge, and disjoint open segments for
  distinct edges.
* `SimpleGraph.geomCCWRotationScheme`: the counterclockwise angular rotation system on a finite
  simple graph with a straight-line planar drawing.

## Main results

* `SimpleGraph.geomCCWRotationScheme_rot_characterization`: no neighbor ray lies strictly
  counterclockwise between a dart and its image under `rot`.
* `SimpleGraph.geomCCWRotationScheme_deleteEdgeDart`: compatibility of the geometric rotation
  scheme with edge deletion.
* `SimpleGraph.geomCCWRotationScheme_crossing_four`: cyclic alternation at a degree-4 vertex
  formed by two transversely crossing straight-line segments.
-/

universe u

namespace SimpleGraph

section

/-- A straight-line planar drawing of a simple graph `G` in `ℂ`: vertices map injectively to
points, no vertex lies on the open segment of any edge, and distinct edges have disjoint open
segments. -/
def IsStraightLinePlanarDrawing {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) : Prop :=
  Function.Injective pos ∧
    (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos u') (pos v')))

/-- Definitional unfolding of `IsStraightLinePlanarDrawing`. -/
theorem isStraightLinePlanarDrawing_def {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) :
    G.IsStraightLinePlanarDrawing pos =
      (Function.Injective pos ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
        (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos u') (pos v')))) := by
  rfl

/-- Characterization of `IsStraightLinePlanarDrawing`. -/
@[simp]
theorem isStraightLinePlanarDrawing_iff {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) :
    G.IsStraightLinePlanarDrawing pos ↔
      Function.Injective pos ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
        (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos u') (pos v'))) := by
  rfl

/-- Passing to a subgraph preserves straight-line planarity. -/
theorem IsStraightLinePlanarDrawing.mono {V : Type u} {H G : SimpleGraph V} {pos : V → ℂ}
    (hle : H ≤ G) (hP : G.IsStraightLinePlanarDrawing pos) :
    H.IsStraightLinePlanarDrawing pos :=
  ⟨hP.1, fun _ _ huv ↦ hP.2.1 (hle huv), fun _ _ _ _ huv huv' hne ↦
    hP.2.2 (hle huv) (hle huv') hne⟩

/-! ### Angular injectivity and cyclic successor on finite sets -/

private lemma finite_dart_u54 {V : Type u} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart ↦ d.toProd)
    (fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl)

private lemma set_finite_exists_min_image {α : Type*} {S : Set α} (hfin : S.Finite)
    (φ : α → ℝ) (hne : S.Nonempty) : ∃ y ∈ S, ∀ z ∈ S, φ y ≤ φ z := by
  classical
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨y, hy, hymin⟩ := hfin.toFinset.exists_min_image φ hne'
  exact ⟨y, hfin.mem_toFinset.mp hy, fun z hz ↦ hymin z (hfin.mem_toFinset.mpr hz)⟩

private lemma pos_sub_ne_zero_u54 {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {u v : V} (huv : G.Adj u v) :
    pos v - pos u ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ huv.ne (hP.1 h).symm)

private lemma mem_openSegment_of_arg_eq_of_norm_lt {a b c : ℂ}
    (hb : b - a ≠ 0) (hc : c - a ≠ 0)
    (harg : Complex.arg (b - a) = Complex.arg (c - a)) (hlt : ‖b - a‖ < ‖c - a‖) :
    b ∈ openSegment ℝ a c := by
  set z₁ : ℂ := b - a
  set z₂ : ℂ := c - a
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hb
  have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hc
  have hscale : (‖z₂‖ : ℂ) * z₁ = (‖z₁‖ : ℂ) * z₂ := by
    calc
      (‖z₂‖ : ℂ) * z₁
          = (‖z₂‖ : ℂ) * ((‖z₁‖ : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I z₁]
      _ = (‖z₁‖ : ℂ) * ((‖z₂‖ : ℂ) * Complex.exp ((Complex.arg z₂ : ℂ) * Complex.I)) := by
        rw [harg]; ring
      _ = (‖z₁‖ : ℂ) * z₂ := by rw [Complex.norm_mul_exp_arg_mul_I z₂]
  refine ⟨1 - ‖z₁‖ / ‖z₂‖, ‖z₁‖ / ‖z₂‖, ?_, div_pos hn₁ hn₂, by ring, ?_⟩
  · rw [sub_pos, div_lt_one hn₂]; exact hlt
  · simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
    have hnz : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₂.ne'
    have hz₁_eq : z₁ = ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * z₂ := by
      field_simp [hnz]
      linear_combination hscale
    calc
      (1 - (‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * a + ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * c
          = a + ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * z₂ := by simp only [z₂]; ring
      _ = a + z₁ := by rw [← hz₁_eq]
      _ = b := by simp only [z₁]; ring

private lemma arg_injOn_neighbor {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (u : V) :
    Set.InjOn (fun w : V ↦ Complex.arg (pos w - pos u)) {w : V | G.Adj u w} := by
  intro w₁ hw₁ w₂ hw₂ harg
  dsimp only at harg
  by_contra hne
  have hz₁ : pos w₁ - pos u ≠ 0 := pos_sub_ne_zero_u54 hP hw₁
  have hz₂ : pos w₂ - pos u ≠ 0 := pos_sub_ne_zero_u54 hP hw₂
  have hn_ne : ‖pos w₁ - pos u‖ ≠ ‖pos w₂ - pos u‖ := by
    intro heq
    have hzeq : pos w₁ - pos u = pos w₂ - pos u := by
      rw [← Complex.norm_mul_exp_arg_mul_I (pos w₁ - pos u),
        ← Complex.norm_mul_exp_arg_mul_I (pos w₂ - pos u), heq, harg]
    exact hne (hP.1 (sub_left_inj.mp hzeq))
  rcases lt_or_gt_of_ne hn_ne with hlt | hgt
  · exact hP.2.1 hw₂ w₁ (mem_openSegment_of_arg_eq_of_norm_lt hz₁ hz₂ harg hlt)
  · exact hP.2.1 hw₁ w₂ (mem_openSegment_of_arg_eq_of_norm_lt hz₂ hz₁ harg.symm hgt)

/-- `IsCycNext S φ x y` asserts that `y` is the immediate cyclic successor of `x` in `S`
with respect to the strictly ordered real key `φ`. -/
private def IsCycNext {α : Type*} (S : Set α) (φ : α → ℝ) (x y : α) : Prop :=
  y ∈ S ∧
    ((∃ z ∈ S, φ x < φ z) → φ x < φ y ∧ ∀ z ∈ S, φ x < φ z → φ y ≤ φ z) ∧
    ((∀ z ∈ S, φ z ≤ φ x) → ∀ z ∈ S, φ y ≤ φ z)

private lemma existsUnique_isCycNext {α : Type*} {S : Set α} (hfin : S.Finite)
    {φ : α → ℝ} (hinj : Set.InjOn φ S) {x : α} (hx : x ∈ S) :
    ∃! y : α, IsCycNext S φ x y := by
  have hex : ∃ y, IsCycNext S φ x y := by
    by_cases hab : ∃ z ∈ S, φ x < φ z
    · set T : Set α := {z ∈ S | φ x < φ z}
      have hTfin : T.Finite := hfin.subset (fun z hz ↦ hz.1)
      have hTne : T.Nonempty := by obtain ⟨z, hzS, hxz⟩ := hab; exact ⟨z, hzS, hxz⟩
      obtain ⟨y, hyT, hymin⟩ := set_finite_exists_min_image hTfin φ hTne
      refine ⟨y, hyT.1, fun _ ↦ ⟨hyT.2, fun z hzS hxz ↦ hymin z ⟨hzS, hxz⟩⟩, fun hall ↦ ?_⟩
      obtain ⟨z, hzS, hxz⟩ := hab
      exact absurd (hall z hzS) (not_le_of_gt hxz)
    · have hall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
      obtain ⟨y, hyS, hymin⟩ := set_finite_exists_min_image hfin φ ⟨x, hx⟩
      exact ⟨y, hyS, fun h ↦ absurd h hab, fun _ z hzS ↦ hymin z hzS⟩
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  apply hinj hy'.1 hy.1
  by_cases hab : ∃ z ∈ S, φ x < φ z
  · have h1 := hy.2.1 hab
    have h2 := hy'.2.1 hab
    exact le_antisymm (h2.2 y hy.1 h1.1) (h1.2 y' hy'.1 h2.1)
  · have hall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
      le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
    exact le_antisymm (hy'.2.2 hall y hy.1) (hy.2.2 hall y' hy'.1)

private lemma isCycNext_neg_of_isCycNext {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y : α} (hx : x ∈ S) (hxy : IsCycNext S φ x y) :
    IsCycNext S (fun z ↦ -φ z) y x := by
  refine ⟨hx, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hxab : ∃ z ∈ S, φ x < φ z
    · obtain ⟨hxy_lt, hmin⟩ := hxy.2.1 hxab
      refine ⟨neg_lt_neg hxy_lt, fun z hzS hzy ↦ ?_⟩
      have hzy' : φ z < φ y := neg_lt_neg_iff.mp hzy
      have hzx : φ z ≤ φ x := by
        by_contra hlt
        exact not_le_of_gt hzy' (hmin z hzS (lt_of_not_ge hlt))
      exact neg_le_neg hzx
    · have hxall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hxab ⟨z, hzS, hlt⟩)
      have hymin : ∀ z ∈ S, φ y ≤ φ z := hxy.2.2 hxall
      obtain ⟨z, hzS, hzy⟩ := hab
      exact absurd (hymin z hzS) (not_le_of_gt (neg_lt_neg_iff.mp hzy))
  · have hymin : ∀ z ∈ S, φ y ≤ φ z := fun z hzS ↦ neg_le_neg_iff.mp (hall z hzS)
    by_cases hxab : ∃ z ∈ S, φ x < φ z
    · exact absurd (hymin x hx) (not_le_of_gt (hxy.2.1 hxab).1)
    · intro z hzS
      exact neg_le_neg (le_of_not_gt (fun hlt ↦ hxab ⟨z, hzS, hlt⟩))

private lemma isCycNext_neg_iff {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    IsCycNext S φ x y ↔ IsCycNext S (fun z ↦ -φ z) y x :=
  ⟨isCycNext_neg_of_isCycNext hx, fun h ↦ by simpa [neg_neg] using isCycNext_neg_of_isCycNext hy h⟩

private lemma isCycNext_diff_of_ne {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y x₀ : α} (hxy : IsCycNext S φ x y) (hy : y ≠ x₀) :
    IsCycNext (S \ {x₀}) φ x y := by
  refine ⟨⟨hxy.1, hy⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨w, ⟨hwS, _⟩, hxw⟩ := hab
    obtain ⟨hxy_lt, hmin⟩ := hxy.2.1 ⟨w, hwS, hxw⟩
    exact ⟨hxy_lt, fun z hz hxz ↦ hmin z hz.1 hxz⟩
  · by_cases hab : ∃ z ∈ S, φ x < φ z
    · exact absurd (hall y ⟨hxy.1, hy⟩) (not_le_of_gt (hxy.2.1 hab).1)
    · have hallS : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
      intro z hz
      exact hxy.2.2 hallS z hz.1

private lemma isCycNext_diff_of_eq {α : Type*} {S : Set α} {φ : α → ℝ} (hinj : Set.InjOn φ S)
    {x x₀ z : α} (hx : x ∈ S) (hxne : x ≠ x₀)
    (h1 : IsCycNext S φ x x₀) (h2 : IsCycNext S φ x₀ z) :
    IsCycNext (S \ {x₀}) φ x z := by
  have hzne : z ≠ x₀ := by
    intro hzeq
    subst hzeq
    by_cases hab : ∃ w ∈ S, φ z < φ w
    · exact lt_irrefl _ (h2.2.1 hab).1
    · have hmax : ∀ w ∈ S, φ w ≤ φ z := fun w hwS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨w, hwS, hlt⟩)
      exact hxne (hinj hx h2.1 (le_antisymm (hmax x hx) (h2.2.2 hmax x hx)))
  refine ⟨⟨h2.1, hzne⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨w, ⟨hwS, hwne⟩, hxw⟩ := hab
    obtain ⟨hxx₀, hmin₁⟩ := h1.2.1 ⟨w, hwS, hxw⟩
    have hx₀w : φ x₀ < φ w :=
      lt_of_le_of_ne (hmin₁ w hwS hxw) (fun heq ↦ hwne (hinj h1.1 hwS heq).symm)
    obtain ⟨hx₀z, hmin₂⟩ := h2.2.1 ⟨w, hwS, hx₀w⟩
    refine ⟨hxx₀.trans hx₀z, fun u hu hxu ↦ ?_⟩
    have hx₀u : φ x₀ < φ u :=
      lt_of_le_of_ne (hmin₁ u hu.1 hxu) (fun heq ↦ hu.2 (hinj h1.1 hu.1 heq).symm)
    exact hmin₂ u hu.1 hx₀u
  · by_cases hxx₀ : φ x < φ x₀
    · have hx₀max : ∀ w ∈ S, φ w ≤ φ x₀ := by
        intro w hwS
        by_cases hwx₀ : w = x₀
        · rw [hwx₀]
        · exact (hall w ⟨hwS, hwx₀⟩).trans hxx₀.le
      intro w hw
      exact h2.2.2 hx₀max w hw.1
    · have hxmax : ∀ w ∈ S, φ w ≤ φ x := by
        intro w hwS
        by_cases hwx₀ : w = x₀
        · rw [hwx₀]; exact le_of_not_gt hxx₀
        · exact hall w ⟨hwS, hwx₀⟩
      have hx₀min : ∀ w ∈ S, φ x₀ ≤ φ w := h1.2.2 hxmax
      have hx₀lt : φ x₀ < φ x :=
        lt_of_le_of_ne (hx₀min x hx) (fun heq ↦ hxne (hinj h1.1 hx heq).symm)
      obtain ⟨_, hmin₂⟩ := h2.2.1 ⟨x, hx, hx₀lt⟩
      intro w hw
      have hx₀w : φ x₀ < φ w :=
        lt_of_le_of_ne (hx₀min w hw.1) (fun heq ↦ hw.2 (hinj h1.1 hw.1 heq).symm)
      exact hmin₂ w hw.1 hx₀w

private noncomputable def dartArg_u54 {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℝ :=
  Complex.arg (pos d.snd - pos d.fst)

private lemma dartArg_injOn_out {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (v : V) :
    Set.InjOn (dartArg_u54 pos) {d : G.Dart | d.fst = v} := by
  intro d₁ hd₁ d₂ hd₂ harg
  have hd₁' : d₁.fst = v := hd₁
  have hd₂' : d₂.fst = v := hd₂
  have hw₁ : G.Adj v d₁.snd := hd₁' ▸ d₁.adj
  have hw₂ : G.Adj v d₂.snd := hd₂' ▸ d₂.adj
  have harg' : Complex.arg (pos d₁.snd - pos v) = Complex.arg (pos d₂.snd - pos v) := by
    simpa [dartArg_u54, hd₁', hd₂'] using harg
  have hsnd : d₁.snd = d₂.snd := arg_injOn_neighbor hP v hw₁ hw₂ harg'
  ext
  · exact hd₁'.trans hd₂'.symm
  · exact hsnd

private lemma existsUnique_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ∃! d' : G.Dart, IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg_u54 pos) d d' := by
  have : Finite G.Dart := finite_dart_u54 G
  exact existsUnique_isCycNext (Set.toFinite _) (dartArg_injOn_out hP d.fst) rfl

private noncomputable def dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) : G.Dart :=
  (existsUnique_dartCycNext hP d).choose

private lemma isCycNext_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg_u54 pos) d (dartCycNext pos hP d) :=
  (existsUnique_dartCycNext hP d).choose_spec.1

private lemma dartCycNext_eq_of_isCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {d d' : G.Dart} (h : IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg_u54 pos) d d') :
    dartCycNext pos hP d = d' :=
  ((existsUnique_dartCycNext hP d).choose_spec.2 d' h).symm

private lemma dartCycPrev_existsUnique {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ∃! d' : G.Dart, IsCycNext {e : G.Dart | e.fst = d.fst} (fun e ↦ -dartArg_u54 pos e) d d' := by
  have : Finite G.Dart := finite_dart_u54 G
  refine existsUnique_isCycNext (Set.toFinite _) ?_ rfl
  intro e₁ he₁ e₂ he₂ heq
  exact dartArg_injOn_out hP d.fst he₁ he₂ (neg_inj.mp heq)

private noncomputable def dartCycPrev {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) : G.Dart :=
  (dartCycPrev_existsUnique hP d).choose

private lemma dartCycPrev_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    dartCycPrev pos hP (dartCycNext pos hP d) = d := by
  have hnext := isCycNext_dartCycNext pos hP d
  have hfst : (dartCycNext pos hP d).fst = d.fst := hnext.1
  have hprev : IsCycNext {e : G.Dart | e.fst = (dartCycNext pos hP d).fst}
      (fun e ↦ -dartArg_u54 pos e) (dartCycNext pos hP d) d := by
    rw [hfst]
    exact isCycNext_neg_of_isCycNext rfl hnext
  exact ((dartCycPrev_existsUnique hP (dartCycNext pos hP d)).choose_spec.2 d hprev).symm

private lemma dartCycNext_dartCycPrev {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    dartCycNext pos hP (dartCycPrev pos hP d) = d := by
  have hprev := (dartCycPrev_existsUnique hP d).choose_spec.1
  have hfst : (dartCycPrev pos hP d).fst = d.fst := hprev.1
  have hnext : IsCycNext {e : G.Dart | e.fst = (dartCycPrev pos hP d).fst}
      (dartArg_u54 pos) (dartCycPrev pos hP d) d := by
    rw [hfst]
    exact (isCycNext_neg_iff hprev.1 rfl).mpr hprev
  exact dartCycNext_eq_of_isCycNext hP hnext

private noncomputable def dartCycPerm {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    Equiv.Perm G.Dart where
  toFun := dartCycNext pos hP
  invFun := dartCycPrev pos hP
  left_inv := dartCycPrev_dartCycNext pos hP
  right_inv := dartCycNext_dartCycPrev pos hP

private lemma dartCycPerm_sameCycle {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    {d₁ d₂ : G.Dart} (hfst : d₁.fst = d₂.fst) :
    (dartCycPerm pos hP).SameCycle d₁ d₂ := by
  classical
  have : Finite G.Dart := finite_dart_u54 G
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  set v : V := d₁.fst
  set S : Set G.Dart := {e : G.Dart | e.fst = v}
  obtain ⟨m, hmS, hmmin⟩ := set_finite_exists_min_image (Set.toFinite S) (dartArg_u54 pos) ⟨d₁, rfl⟩
  have hreach : ∀ k : ℕ, ∀ w : G.Dart, w.fst = v →
      (Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg_u54 pos e < dartArg_u54 pos w)).card = k →
      (dartCycPerm pos hP).SameCycle m w := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro w hw hcard
      by_cases hwm : w = m
      · rw [hwm]
      · set w' : G.Dart := (dartCycPerm pos hP).symm w
        have hw'fst : w'.fst = v :=
          (dartCycPrev_existsUnique hP w).choose_spec.1.1.trans hw
        have hw'next : IsCycNext S (dartArg_u54 pos) w' w := by
          have h1 := isCycNext_dartCycNext pos hP w'
          have h2 : dartCycNext pos hP w' = w := (dartCycPerm pos hP).apply_symm_apply w
          simpa [S, h2, hw'fst] using h1
        have hneg : IsCycNext S (fun e ↦ -dartArg_u54 pos e) w w' :=
          isCycNext_neg_of_isCycNext hw'fst hw'next
        have hm_lt : dartArg_u54 pos m < dartArg_u54 pos w :=
          lt_of_le_of_ne (hmmin w hw) (fun heq ↦ hwm (dartArg_injOn_out hP v hw hmS heq.symm))
        have hw'_lt : dartArg_u54 pos w' < dartArg_u54 pos w :=
          neg_lt_neg_iff.mp (hneg.2.1 ⟨m, hmS, neg_lt_neg hm_lt⟩).1
        have hss : Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg_u54 pos e < dartArg_u54 pos w')
            ⊂ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg_u54 pos e < dartArg_u54 pos w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he.1, he.2.trans hw'_lt⟩
          · have hmem : w' ∈ Finset.univ.filter
                (fun e : G.Dart ↦ e.fst = v ∧ dartArg_u54 pos e < dartArg_u54 pos w) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw'fst, hw'_lt⟩
            rw [← heq] at hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact lt_irrefl _ hmem.2
        have hsc' := ih _ (hcard ▸ Finset.card_lt_card hss) w' hw'fst rfl
        have hstep : (dartCycPerm pos hP).SameCycle w' w :=
          ⟨1, by rw [zpow_one]; exact (dartCycPerm pos hP).apply_symm_apply w⟩
        exact hsc'.trans hstep
  exact (hreach _ d₁ rfl rfl).symm.trans (hreach _ d₂ hfst.symm rfl)

/-- The canonical counterclockwise angular rotation scheme induced by a straight-line planar
drawing `pos : V → ℂ` of a finite simple graph `G`. -/
noncomputable def geomCCWRotationScheme {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    G.RotationScheme where
  rot := dartCycPerm pos hP
  fst_rot d := (isCycNext_dartCycNext pos hP d).1
  sameCycle_of_fst_eq hfst := dartCycPerm_sameCycle pos hP hfst

/-- Cyclic angular characterization of `geomCCWRotationScheme`: no neighbor ray lies strictly
counterclockwise between a dart and its image under `rot`. -/
theorem geomCCWRotationScheme_rot_characterization {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    let d' := (geomCCWRotationScheme G pos hP).rot d
    (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst) →
      ∀ w : V, G.Adj d.fst w →
        ¬ (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos w - pos d.fst) ∧
           Complex.arg (pos w - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst))) ∧
    (Complex.arg (pos d'.snd - pos d.fst) ≤ Complex.arg (pos d.snd - pos d.fst) →
      ∀ w : V, G.Adj d.fst w →
        ¬ (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos w - pos d.fst) ∨
           Complex.arg (pos w - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst))) := by
  intro d'
  have hcyc : IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg_u54 pos) d d' :=
    isCycNext_dartCycNext pos hP d
  have hfst' : d'.fst = d.fst := hcyc.1
  constructor
  · intro hlt w hw ⟨h1, h2⟩
    let dw : G.Dart := ⟨(d.fst, w), hw⟩
    have hle := (hcyc.2.1 ⟨dw, rfl, h1⟩).2 dw rfl h1
    exact not_le_of_gt h2 (by simpa [dartArg_u54, hfst', dw] using hle)
  · intro hle w hw hor
    let dw : G.Dart := ⟨(d.fst, w), hw⟩
    have hno : ¬ ∃ z ∈ {e : G.Dart | e.fst = d.fst}, dartArg_u54 pos d < dartArg_u54 pos z := by
      intro hab
      exact not_le_of_gt (by simpa [dartArg_u54, hfst'] using (hcyc.2.1 hab).1) hle
    have hall : ∀ z ∈ {e : G.Dart | e.fst = d.fst}, dartArg_u54 pos z ≤ dartArg_u54 pos d := fun z hz ↦
      le_of_not_gt (fun hgt ↦ hno ⟨z, hz, hgt⟩)
    rcases hor with hgt | hlt
    · exact not_le_of_gt hgt (by simpa [dartArg_u54, dw] using hall dw rfl)
    · exact not_le_of_gt hlt (by simpa [dartArg_u54, hfst', dw] using hcyc.2.2 hall dw rfl)

/-- Deleting an edge from the geometric counterclockwise rotation scheme yields the geometric
counterclockwise rotation scheme of the edge-deleted subgraph. -/
theorem geomCCWRotationScheme_deleteEdgeDart {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) (d₁ : G.Dart) :
    (geomCCWRotationScheme G pos hP).deleteEdgeDart d₁ =
      geomCCWRotationScheme (G.deleteEdges {d₁.edge}) pos
        (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge})) := by
  classical
  have : Finite G.Dart := finite_dart_u54 G
  let R := geomCCWRotationScheme G pos hP
  let H := G.deleteEdges {d₁.edge}
  let hPH := hP.mono (SimpleGraph.deleteEdges_le {d₁.edge} : H ≤ G)
  let RH := geomCCWRotationScheme H pos hPH
  let e := deleteEdgeDartEquiv G d₁.edge
  apply RotationScheme.ext
  ext1 d
  suffices h : (e ((R.deleteEdgeDart d₁).rot d)).1 = (e (RH.rot d)).1 by
    exact e.injective (Subtype.ext h)
  have hLHS : (e ((R.deleteEdgeDart d₁).rot d)).1 = deleteEdgeAmbientRot R d₁ (e d).1 := by
    change (e (e.symm ⟨deleteEdgeAmbientRot R d₁ (e d).1, _⟩)).1 = _
    rw [Equiv.apply_symm_apply]
  rw [hLHS]
  set x : G.Dart := (e d).1
  set y : G.Dart := (e (RH.rot d)).1
  have hxne : x.edge ≠ d₁.edge := (e d).2
  have hx_ne₁ : x ≠ d₁ := fun heq ↦ hxne (by simp [heq])
  have hx_ne₂ : x ≠ d₁.symm := fun heq ↦ hxne (by simp [heq])
  have hRH : IsCycNext {z : H.Dart | z.fst = d.fst} (dartArg_u54 pos) d (RH.rot d) :=
    isCycNext_dartCycNext pos hPH d
  have hxfst : x.fst = d.fst := deleteEdgeDartEquiv_fst G d₁.edge d
  have hyfst : y.fst = x.fst :=
    (deleteEdgeDartEquiv_fst G d₁.edge (RH.rot d)).trans (hRH.1.trans hxfst.symm)
  have harg_e : ∀ z : H.Dart, dartArg_u54 pos (e z).1 = dartArg_u54 pos z := fun z ↦ by
    simp [dartArg_u54, e, deleteEdgeDartEquiv_fst, deleteEdgeDartEquiv_snd]
  have hmem_iff : ∀ z : G.Dart,
      (z.fst = x.fst ∧ z.edge ≠ d₁.edge) ↔ ∃ w : H.Dart, w.fst = d.fst ∧ (e w).1 = z := by
    intro z
    constructor
    · rintro ⟨hzf, hze⟩
      refine ⟨e.symm ⟨z, hze⟩, ?_, by simp⟩
      simpa [hxfst] using (deleteEdgeDartEquiv_fst G d₁.edge (e.symm ⟨z, hze⟩)).symm.trans hzf
    · rintro ⟨w, hwf, rfl⟩
      exact ⟨(deleteEdgeDartEquiv_fst G d₁.edge w).trans (hwf.trans hxfst.symm), (e w).2⟩
  have hy_cyc : IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg_u54 pos) x y := by
    refine ⟨⟨hyfst, (e (RH.rot d)).2⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
    · obtain ⟨z, hz, hxz⟩ := hab
      obtain ⟨w, hwf, rfl⟩ := (hmem_iff z).mp hz
      obtain ⟨hltH, hminH⟩ := hRH.2.1 ⟨w, hwf, by simpa [x, harg_e] using hxz⟩
      refine ⟨by simpa [x, y, harg_e] using hltH, fun u hu hxu ↦ ?_⟩
      obtain ⟨w', hw'f, rfl⟩ := (hmem_iff u).mp hu
      simpa [y, harg_e] using hminH w' hw'f (by simpa [x, harg_e] using hxu)
    · have hallH : ∀ w ∈ {w : H.Dart | w.fst = d.fst}, dartArg_u54 pos w ≤ dartArg_u54 pos d := by
        intro w hwf
        simpa [x, harg_e] using hall (e w).1 ((hmem_iff (e w).1).mpr ⟨w, hwf, rfl⟩)
      intro u hu
      obtain ⟨w', hw'f, rfl⟩ := (hmem_iff u).mp hu
      simpa [y, harg_e] using hRH.2.2 hallH w' hw'f
  have hr_cyc : IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg_u54 pos) x
      (deleteEdgeAmbientRot R d₁ x) := by
    have hstep1 : (Equiv.swap d₁ (R.rot d₁) * R.rot) x =
        if R.rot x = d₁ then R.rot d₁ else R.rot x := by
      change Equiv.swap d₁ (R.rot d₁) (R.rot x) = _
      split_ifs with h
      · rw [h, Equiv.swap_apply_left]
      · exact Equiv.swap_apply_of_ne_of_ne h (fun heq ↦ hx_ne₁ (R.rot.injective heq))
    have hx_amb : deleteEdgeAmbientRot R d₁ x =
        if R.rot x = d₁ then R.rot d₁
        else if R.rot x = d₁.symm then R.rot d₁.symm
        else R.rot x := by
      change Equiv.swap d₁.symm (R.rot d₁.symm) ((Equiv.swap d₁ (R.rot d₁) * R.rot) x) = _
      by_cases h1 : R.rot x = d₁
      · rw [hstep1, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ d₁.fst_ne_snd ((R.fst_rot d₁).symm.trans (congrArg (fun d ↦ d.fst) h)))
          (fun h ↦ d₁.symm_ne (R.rot.injective h).symm)
      · rw [hstep1, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        split_ifs with h2
        · rw [h2, Equiv.swap_apply_left]
        · exact Equiv.swap_apply_of_ne_of_ne h2 (fun heq ↦ hx_ne₂ (R.rot.injective heq))
    rw [hx_amb]
    have hskip : ∀ {x₀ : G.Dart}, x₀.fst = x.fst → x ≠ x₀ →
        {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} =
          {z : G.Dart | z.fst = x.fst} \ {x₀} →
        IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg_u54 pos) x
          (if R.rot x = x₀ then R.rot x₀ else R.rot x) := by
      intro x₀ hx₀f hne hset
      rw [hset]
      split_ifs with h
      · exact isCycNext_diff_of_eq (dartArg_injOn_out hP x.fst) rfl hne
          (by rw [← h]; exact isCycNext_dartCycNext pos hP x)
          (by rw [← hx₀f]; exact isCycNext_dartCycNext pos hP x₀)
      · exact isCycNext_diff_of_ne (isCycNext_dartCycNext pos hP x) h
    by_cases hxf1 : x.fst = d₁.fst
    · have hne2 : R.rot x ≠ d₁.symm := fun heq ↦
        d₁.fst_ne_snd (hxf1.symm.trans ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq)))
      simp only [hne2, ↓reduceIte]
      refine hskip hxf1.symm hx_ne₁ ?_
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        ne_eq, dart_edge_eq_iff, not_or]
      exact ⟨fun ⟨hzf, h1, _⟩ ↦ ⟨hzf, h1⟩, fun ⟨hzf, h1⟩ ↦ ⟨hzf, h1, fun heq ↦
        d₁.fst_ne_snd (hxf1.symm.trans (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)))⟩⟩
    · by_cases hxf2 : x.fst = d₁.snd
      · have hne1 : R.rot x ≠ d₁ := fun heq ↦
          hxf1 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        simp only [hne1, ↓reduceIte]
        refine hskip hxf2.symm hx_ne₂ ?_
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
          ne_eq, dart_edge_eq_iff, not_or]
        exact ⟨fun ⟨hzf, _, h2⟩ ↦ ⟨hzf, h2⟩, fun ⟨hzf, h2⟩ ↦ ⟨hzf, fun heq ↦
          hxf1 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)), h2⟩⟩
      · have hne1 : R.rot x ≠ d₁ := fun heq ↦
          hxf1 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        have hne2 : R.rot x ≠ d₁.symm := fun heq ↦
          hxf2 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        simp only [hne1, hne2, ↓reduceIte]
        have hset : {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} =
            {z : G.Dart | z.fst = x.fst} := by
          ext z
          simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp, ne_eq, dart_edge_eq_iff, not_or]
          intro hzf
          exact ⟨fun heq ↦ hxf1 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)),
            fun heq ↦ hxf2 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq))⟩
        rw [hset]
        exact isCycNext_dartCycNext pos hP x
  have hinj : Set.InjOn (dartArg_u54 pos) {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} :=
    (dartArg_injOn_out hP x.fst).mono (fun _ hz ↦ hz.1)
  exact (existsUnique_isCycNext (Set.toFinite _) hinj ⟨rfl, hxne⟩).unique hr_cyc hy_cyc


end
end SimpleGraph
end Unit54

section Unit55
-- PlaneEuler433.PolygonalWinding
/- Adapted for Lean 4.33.1 from formal-papers/PaperLib/Combinatorics/PlanarIncidence/PolygonalWinding.lean lines 1–484 (Apache-2.0). Trimmed unrelated results, redirected imports and switched to non-module layout. -/







/-!
# Polygonal Winding Numbers and Edge-Midpoint Jordan Separation

This module defines the locus of a closed polygonal curve in `ℂ` and its polygonal winding
number (as a sum of signed turning angles), establishes that the winding number is a locally
constant integer multiple of `2π` on the complement of the polygon, and proves an elementary
edge-midpoint Jordan separation theorem showing that points on opposite sides of any simple
edge have distinct winding numbers. All results are proved under standard Lean axioms.

## Main definitions

* `Complex.polygonLocus`: the union of the closed line segments joining consecutive vertices
  of a closed polygon `w : Fin n → ℂ`.
* `Complex.polygonalWinding`: the sum of `Complex.arg ((w (i + 1) - z) / (w i - z))` over
  all edges `i : Fin n`.

## Main results

* `Complex.div_sub_mem_slitPlane_of_notMem_segment`: for `z` outside the segment `[a, b]`,
  the quotient `(b - z) / (a - z)` lies in `Complex.slitPlane`.
* `Complex.exists_int_mul_two_pi_eq_polygonalWinding`: outside `polygonLocus w`, the polygonal
  winding number is an integer multiple of `2 * Real.pi`.
* `Complex.continuousOn_polygonalWinding`: `polygonalWinding w` is continuous on the
  complement of `polygonLocus w`.
* `Complex.polygonalWinding_eq_of_path`: `polygonalWinding w` is invariant along paths in
  the complement of `polygonLocus w`.
* `Complex.exists_pos_polygonalWinding_ne_across_edge`: points sufficiently close to the
  midpoint of an edge missed by all other edges, displaced along the two opposite unit normals,
  lie outside `polygonLocus w` and have distinct polygonal winding numbers.
-/

section

namespace Complex

/-- The closed polygonal locus in `ℂ` formed by joining consecutive vertices `w i` and
`w (i + 1)` (with cyclic indexing on `Fin n`). -/
noncomputable def polygonLocus {n : ℕ} [NeZero n] (w : Fin n → ℂ) : Set ℂ :=
  ⋃ i : Fin n, segment ℝ (w i) (w (i + 1))

/-- Unfolding identity for `polygonLocus`. -/
theorem polygonLocus_def {n : ℕ} [NeZero n] (w : Fin n → ℂ) :
    polygonLocus w = ⋃ i : Fin n, segment ℝ (w i) (w (i + 1)) := by
  rfl

/-- Membership characterization for `polygonLocus`. -/
@[simp]
theorem mem_polygonLocus_iff {n : ℕ} [NeZero n] (w : Fin n → ℂ) {z : ℂ} :
    z ∈ polygonLocus w ↔ ∃ i : Fin n, z ∈ segment ℝ (w i) (w (i + 1)) := by
  simp [polygonLocus_def]

/-- The polygonal winding number of a closed polygon `w : Fin n → ℂ` around `z : ℂ`,
defined as the sum of the principal signed turning angles across all edges. -/
noncomputable def polygonalWinding {n : ℕ} [NeZero n] (w : Fin n → ℂ) (z : ℂ) : ℝ :=
  ∑ i : Fin n, Complex.arg ((w (i + 1) - z) / (w i - z))

/-- Unfolding identity for `polygonalWinding`. -/
theorem polygonalWinding_def {n : ℕ} [NeZero n] (w : Fin n → ℂ) (z : ℂ) :
    polygonalWinding w z = ∑ i : Fin n, Complex.arg ((w (i + 1) - z) / (w i - z)) := by
  rfl

/-- If `z` does not lie on the closed segment between `a` and `b`, then `(b - z) / (a - z)`
lies in the slit plane `ℂ \ (-∞, 0]`. -/
theorem div_sub_mem_slitPlane_of_notMem_segment {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    (b - z) / (a - z) ∈ Complex.slitPlane := by
  have haz : a - z ≠ 0 := by
    intro h
    have hza : z = a := (sub_eq_zero.mp h).symm
    exact hz (hza ▸ left_mem_segment ℝ a b)
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  rcases h with ⟨hre, him⟩
  set c : ℂ := (b - z) / (a - z)
  set r : ℝ := -c.re
  have hr : 0 ≤ r := neg_nonneg.mpr hre
  have hc : c = (-r : ℂ) := by
    apply Complex.ext
    · simp [r]
    · simp [him]
  have hbz : b - z = (-r : ℂ) * (a - z) := by
    calc
      b - z = c * (a - z) := (div_mul_cancel₀ (b - z) haz).symm
      _ = (-r : ℂ) * (a - z) := by rw [hc]
  have h1r : (0 : ℝ) < 1 + r := by linarith
  have h1r_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1r
  have h1rC : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast h1r_ne
  have hcomb : ((1 : ℂ) + (r : ℂ)) * z = (r : ℂ) * a + b := by
    linear_combination -hbz
  refine hz ⟨r / (1 + r), 1 / (1 + r), div_nonneg hr h1r.le, div_nonneg zero_le_one h1r.le, ?_, ?_⟩
  · field_simp [h1r_ne]
    ring
  · simp only [Complex.real_smul]
    apply mul_left_cancel₀ h1rC
    calc
      ((1 : ℂ) + (r : ℂ)) * (((r / (1 + r) : ℝ) : ℂ) * a + ((1 / (1 + r) : ℝ) : ℂ) * b)
          = (r : ℂ) * a + b := by
            push_cast
            field_simp [h1rC]
      _ = ((1 : ℂ) + (r : ℂ)) * z := hcomb.symm

private lemma vertex_sub_ne_zero_of_notMem_polygonLocus {n : ℕ} [NeZero n]
    {w : Fin n → ℂ} {z : ℂ} (hz : z ∉ polygonLocus w) (i : Fin n) :
    w i - z ≠ 0 := by
  intro h
  have hzw : z = w i := (sub_eq_zero.mp h).symm
  exact hz (mem_polygonLocus_iff w |>.mpr ⟨i, hzw ▸ left_mem_segment ℝ (w i) (w (i + 1))⟩)

private lemma prod_div_succ_eq_one {n : ℕ} [NeZero n] {α : Type*} [CommGroupWithZero α]
    (f : Fin n → α) (hf : ∀ i : Fin n, f i ≠ 0) :
    ∏ i : Fin n, f (i + 1) / f i = 1 := by
  rw [Finset.prod_div_distrib]
  have hshift : ∏ i : Fin n, f (i + 1) = ∏ i : Fin n, f i :=
    Fintype.prod_equiv (Equiv.addRight (1 : Fin n)) (fun i => f (i + 1)) f (fun _ => rfl)
  rw [hshift]
  exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hf i)

/-- At every point outside `polygonLocus w`, the polygonal winding number is an integer
multiple of `2 * Real.pi`. -/
theorem exists_int_mul_two_pi_eq_polygonalWinding {n : ℕ} [NeZero n] (w : Fin n → ℂ)
    {z : ℂ} (hz : z ∉ polygonLocus w) :
    ∃ m : ℤ, polygonalWinding w z = (m : ℝ) * (2 * Real.pi) := by
  let c : Fin n → ℂ := fun i => (w (i + 1) - z) / (w i - z)
  have hne : ∀ i : Fin n, w i - z ≠ 0 := vertex_sub_ne_zero_of_notMem_polygonLocus hz
  have hprod_c : ∏ i : Fin n, c i = 1 :=
    prod_div_succ_eq_one (fun i => w i - z) hne
  have hprod_norm : ∏ i : Fin n, ‖c i‖ = 1 := by
    have hnorm_eq : (fun i => ‖c i‖) = fun i => ‖w (i + 1) - z‖ / ‖w i - z‖ := by
      ext i
      exact norm_div _ _
    rw [hnorm_eq]
    exact prod_div_succ_eq_one (fun i => ‖w i - z‖) fun i => norm_ne_zero_iff.mpr (hne i)
  have hpolar :
      (∏ i : Fin n, (‖c i‖ : ℂ)) *
        (∏ i : Fin n, Complex.exp ((Complex.arg (c i) : ℂ) * Complex.I)) =
      ∏ i : Fin n, c i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Complex.norm_mul_exp_arg_mul_I (c i)
  have hexp : Complex.exp ((polygonalWinding w z : ℂ) * Complex.I) = 1 := by
    have h1 : (∏ i : Fin n, (‖c i‖ : ℂ)) = 1 := by
      rw [← Complex.ofReal_prod, hprod_norm, Complex.ofReal_one]
    have h2 :
        (∏ i : Fin n, Complex.exp ((Complex.arg (c i) : ℂ) * Complex.I)) =
          Complex.exp ((polygonalWinding w z : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, polygonalWinding_def]
    rw [h1, one_mul, h2, hprod_c] at hpolar
    exact hpolar
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨m, hm⟩
  refine ⟨m, Complex.ofReal_injective ?_⟩
  apply mul_right_cancel₀ Complex.I_ne_zero
  calc
    (polygonalWinding w z : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring

private lemma continuousAt_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℝ) (z : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun ζ => ∑ i ∈ s, f i ζ) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousAt_const (y := (0 : ℝ)))
  | @insert a s ha ih =>
    have hsum : (fun ζ => ∑ i ∈ insert a s, f i ζ) = fun ζ => f a ζ + ∑ i ∈ s, f i ζ := by
      ext ζ
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_arg_edge {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    ContinuousAt (fun ζ : ℂ => Complex.arg ((b - ζ) / (a - ζ))) z := by
  have haz : a - z ≠ 0 := by
    intro h
    exact hz ((sub_eq_zero.mp h).symm ▸ left_mem_segment ℝ a b)
  have hdiv : ContinuousAt (fun ζ : ℂ => (b - ζ) / (a - ζ)) z :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) haz
  have harg : ContinuousAt Complex.arg ((b - z) / (a - z)) :=
    Complex.continuousAt_arg (div_sub_mem_slitPlane_of_notMem_segment hz)
  exact ContinuousAt.comp (g := Complex.arg) (f := fun ζ : ℂ => (b - ζ) / (a - ζ)) harg hdiv

/-- The polygonal winding number is continuous on the complement of `polygonLocus w`. -/
theorem continuousOn_polygonalWinding {n : ℕ} [NeZero n] (w : Fin n → ℂ) :
    ContinuousOn (polygonalWinding w) (polygonLocus w)ᶜ := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hfun : polygonalWinding w =
      fun ζ => ∑ i : Fin n, Complex.arg ((w (i + 1) - ζ) / (w i - ζ)) := by
    ext ζ
    exact polygonalWinding_def w ζ
  rw [hfun]
  refine continuousAt_finset_sum_aux Finset.univ _ z fun i _ => continuousAt_arg_edge ?_
  intro hmem
  exact hz (mem_polygonLocus_iff w |>.mpr ⟨i, hmem⟩)

/-- The polygonal winding number is constant along any continuous path that avoids
`polygonLocus w`. -/
theorem polygonalWinding_eq_of_path {n : ℕ} [NeZero n] (w : Fin n → ℂ) {z₁ z₂ : ℂ}
    (γ : Path z₁ z₂) (hγ : ∀ t, γ t ∉ polygonLocus w) :
    polygonalWinding w z₁ = polygonalWinding w z₂ := by
  let f : unitInterval → ℝ := fun t => polygonalWinding w (γ t) / (2 * Real.pi)
  have hf_cont : Continuous f := by
    have hcomp : Continuous (fun t : unitInterval => polygonalWinding w (γ t)) :=
      (continuousOn_polygonalWinding w).comp_continuous γ.continuous hγ
    exact hcomp.div_const (2 * Real.pi)
  have hf_int : ∀ t : unitInterval, ∃ m : ℤ, f t = (m : ℝ) := by
    intro t
    rcases exists_int_mul_two_pi_eq_polygonalWinding w (hγ t) with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    simp only [f, hm]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact mul_div_cancel_right₀ (m : ℝ) hpi
  let g : unitInterval → ℤ := fun t => Classical.choose (hf_int t)
  have hg_spec : ∀ t : unitInterval, f t = (g t : ℝ) := fun t => Classical.choose_spec (hf_int t)
  have hg_cont : Continuous g := by
    rw [continuous_discrete_rng]
    intro m
    have hpre : g ⁻¹' {m} = f ⁻¹' Metric.ball (m : ℝ) (1 / 2) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball, Real.dist_eq, hg_spec t]
      constructor
      · intro h
        rw [h, sub_self, abs_zero]
        norm_num
      · intro h
        rcases abs_lt.mp h with ⟨hlo, hhi⟩
        have hlt1 : g t - m < (1 : ℤ) := by
          apply Int.cast_lt (R := ℝ) |>.mp
          push_cast
          linarith
        have hgt1 : (-1 : ℤ) < g t - m := by
          apply Int.cast_lt (R := ℝ) |>.mp
          push_cast
          linarith
        omega
    rw [hpre]
    exact Metric.isOpen_ball.preimage hf_cont
  have hg_eq : g 0 = g 1 := (isPreconnected_range hg_cont).subsingleton (Set.mem_range_self 0) (Set.mem_range_self 1)
  have hf_eq : f 0 = f 1 := by rw [hg_spec 0, hg_spec 1, hg_eq]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hwind : polygonalWinding w (γ 0) = polygonalWinding w (γ 1) := by
    dsimp only [f] at hf_eq
    simpa only [div_mul_cancel₀ _ hpi] using congrArg (fun z => z * (2 * Real.pi)) hf_eq
  simpa using hwind

private lemma midpoint_normal_notMem_segment {a b : ℂ} (hne : a ≠ b) {s : ℝ} (hs : s ≠ 0) :
    (a + b) / 2 + (s : ℂ) * Complex.I * ((b - a) / (‖b - a‖ : ℂ)) ∉ segment ℝ a b := by
  intro hmem
  rcases hmem with ⟨x, y, _, _, hxy, hcomb⟩
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hL : (‖b - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)
  set u : ℂ := (b - a) / (‖b - a‖ : ℂ)
  have hu : u ≠ 0 := div_ne_zero hd hL
  have hmid_diff :
      (x • a + y • b) - (a + b) / 2 = (((y - x) * (‖b - a‖ / 2) : ℝ) : ℂ) * u := by
    simp only [Complex.real_smul, u]
    have hxyC : (x : ℂ) + (y : ℂ) = 1 := by exact_mod_cast hxy
    have hyC : (y : ℂ) = 1 - (x : ℂ) := by linear_combination hxyC
    push_cast
    rw [hyC]
    field_simp [hL]
    ring
  have hdiff : (x • a + y • b) - (a + b) / 2 = (s : ℂ) * Complex.I * u := by
    rw [hcomb]
    ring
  have heq : (((y - x) * (‖b - a‖ / 2) : ℝ) : ℂ) = (s : ℂ) * Complex.I :=
    mul_right_cancel₀ hu (hmid_diff.symm.trans hdiff)
  have him := congr_arg Complex.im heq
  simp at him
  exact hs him.symm

private lemma pi_div_two_lt_arg_of_re_neg_im_pos {c : ℂ} (hre : c.re < 0) (him : 0 < c.im) :
    Real.pi / 2 < Complex.arg c := by
  have hc : c ≠ 0 := fun h => by simp [h] at him
  have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcos_neg : Real.cos (Complex.arg c) < 0 := by
    rw [Complex.cos_arg hc]
    exact div_neg_of_neg_of_pos hre hnorm
  have harg_nonneg : 0 ≤ Complex.arg c :=
    not_lt.mp fun h => not_lt.mpr him.le (Complex.arg_neg_iff.mp h)
  by_contra hle
  push Not at hle
  have hcos_nonneg : 0 ≤ Real.cos (Complex.arg c) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
  linarith

private lemma arg_lt_neg_pi_div_two_of_re_neg_im_neg {c : ℂ} (hre : c.re < 0) (him : c.im < 0) :
    Complex.arg c < -(Real.pi / 2) := by
  have hc : c ≠ 0 := fun h => by simp [h] at him
  have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcos_neg : Real.cos (Complex.arg c) < 0 := by
    rw [Complex.cos_arg hc]
    exact div_neg_of_neg_of_pos hre hnorm
  have harg_neg : Complex.arg c < 0 := Complex.arg_neg_iff.mpr him
  by_contra hle
  push Not at hle
  have hcos_nonneg : 0 ≤ Real.cos (Complex.arg c) :=
    Real.cos_nonneg_of_mem_Icc ⟨hle, by linarith [Real.pi_pos]⟩
  linarith

private lemma edge_ratio_midpoint_normal {a b : ℂ} (hne : a ≠ b) (s : ℝ) :
    let m := (a + b) / 2
    let u := (b - a) / (‖b - a‖ : ℂ)
    let r := ‖b - a‖ / 2
    let z := m + (s : ℂ) * Complex.I * u
    (b - z) / (a - z) =
      (((s ^ 2 - r ^ 2) / (r ^ 2 + s ^ 2) : ℝ) : ℂ) +
        (((2 * r * s) / (r ^ 2 + s ^ 2) : ℝ) : ℂ) * Complex.I := by
  intro m u r z
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hL_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hd
  have hr_pos : 0 < r := half_pos hL_pos
  have hL : (‖b - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)
  have hu : u ≠ 0 := div_ne_zero hd hL
  have hden_pos : 0 < r ^ 2 + s ^ 2 := by positivity
  have hden_ne : (r ^ 2 + s ^ 2 : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hdenC : (r : ℂ) ^ 2 + (s : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_ne
  have hnum : b - z = ((r : ℂ) - (s : ℂ) * Complex.I) * u := by
    simp only [z, m, u, r]
    push_cast
    field_simp [hL]
    ring
  have hden : a - z = (-(r : ℂ) - (s : ℂ) * Complex.I) * u := by
    simp only [z, m, u, r]
    push_cast
    field_simp [hL]
    ring
  have hqden_ne : (-(r : ℂ) - (s : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  rw [hnum, hden, mul_div_mul_right _ _ hu]
  rw [div_eq_iff hqden_ne]
  push_cast
  field_simp [hdenC]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Edge-midpoint Jordan separation for polygons: if the midpoint of a nondegenerate edge `i₀`
does not lie on any other edge of `w`, then for all sufficiently small `ε > 0`, the two points
displaced by `± ε` along the unit normal at the midpoint both avoid `polygonLocus w` and have
distinct polygonal winding numbers. -/
theorem exists_pos_polygonalWinding_ne_across_edge {n : ℕ} [NeZero n] (w : Fin n → ℂ)
    (i₀ : Fin n) (hne : w i₀ ≠ w (i₀ + 1))
    (hmid : ∀ i : Fin n, i ≠ i₀ →
      (w i₀ + w (i₀ + 1)) / 2 ∉ segment ℝ (w i) (w (i + 1))) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      let m := (w i₀ + w (i₀ + 1)) / 2
      let u := (w (i₀ + 1) - w i₀) / (‖w (i₀ + 1) - w i₀‖ : ℂ)
      let zPos := m + (ε : ℂ) * Complex.I * u
      let zNeg := m - (ε : ℂ) * Complex.I * u
      zPos ∉ polygonLocus w ∧ zNeg ∉ polygonLocus w ∧
        polygonalWinding w zPos ≠ polygonalWinding w zNeg := by
  set m : ℂ := (w i₀ + w (i₀ + 1)) / 2
  set d : ℂ := w (i₀ + 1) - w i₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hL_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  set u : ℂ := d / (‖d‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
    exact div_self (ne_of_gt hL_pos)
  set r : ℝ := ‖d‖ / 2
  have hr_pos : 0 < r := half_pos hL_pos
  set otherEdges : Set ℂ := ⋃ i ∈ Finset.univ.erase i₀, segment ℝ (w i) (w (i + 1))
  have hother_closed : IsClosed otherEdges :=
    (Finset.finite_toSet (Finset.univ.erase i₀)).isClosed_biUnion fun i _ => by
      have hcomp : IsCompact (segment ℝ (w i) (w (i + 1))) := by
        rw [segment_eq_image]
        exact isCompact_Icc.image (by fun_prop)
      exact hcomp.isClosed
  have hm_notMem_other : m ∉ otherEdges := by
    simp only [otherEdges, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    rintro ⟨i, hi, hmem⟩
    exact hmid i hi hmem
  rcases Metric.isOpen_iff.mp hother_closed.isOpen_compl m hm_notMem_other with ⟨r₁, hr₁_pos, hr₁⟩
  let g : ℂ → ℝ :=
    fun ζ => ∑ i ∈ Finset.univ.erase i₀, Complex.arg ((w (i + 1) - ζ) / (w i - ζ))
  have hg_cont : ContinuousAt g m :=
    continuousAt_finset_sum_aux (Finset.univ.erase i₀) _ m fun i hi =>
      continuousAt_arg_edge (hmid i (Finset.mem_erase.mp hi).1)
  rcases Metric.continuousAt_iff.mp hg_cont (Real.pi / 4) (by positivity) with ⟨r₂, hr₂_pos, hr₂⟩
  refine ⟨min (min r₁ r₂) r, lt_min (lt_min hr₁_pos hr₂_pos) hr_pos, fun ε hε_pos hε_lt => ?_⟩
  have hε_r₁ : ε < r₁ := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_r₂ : ε < r₂ := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_r : ε < r := lt_of_lt_of_le hε_lt (min_le_right _ _)
  dsimp only
  set zPos : ℂ := m + (ε : ℂ) * Complex.I * u
  set zNeg : ℂ := m - (ε : ℂ) * Complex.I * u
  have hzNeg_eq : zNeg = m + ((-ε : ℝ) : ℂ) * Complex.I * u := by
    simp only [zNeg, Complex.ofReal_neg]
    ring
  have hdist_pos : dist zPos m = ε := by
    rw [dist_eq_norm]
    have hsub : zPos - m = (ε : ℂ) * Complex.I * u := by simp [zPos]
    rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Complex.norm_I, hu_norm, mul_one, mul_one]
  have hdist_neg : dist zNeg m = ε := by
    rw [dist_eq_norm]
    have hsub : zNeg - m = -((ε : ℂ) * Complex.I * u) := by simp [zNeg]
    rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Complex.norm_I, hu_norm, mul_one, mul_one]
  have hzPos_notMem : zPos ∉ polygonLocus w := by
    rw [mem_polygonLocus_iff]
    rintro ⟨i, hi⟩
    by_cases h : i = i₀
    · subst h
      exact midpoint_normal_notMem_segment hne (ne_of_gt hε_pos) hi
    · have hball : zPos ∈ Metric.ball m r₁ := by
        rw [Metric.mem_ball, hdist_pos]
        exact hε_r₁
      have hnot : zPos ∉ otherEdges := hr₁ hball
      exact hnot (Set.mem_biUnion (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩) hi)
  have hzNeg_notMem : zNeg ∉ polygonLocus w := by
    rw [mem_polygonLocus_iff]
    rintro ⟨i, hi⟩
    by_cases h : i = i₀
    · subst h
      rw [hzNeg_eq] at hi
      exact midpoint_normal_notMem_segment hne (neg_ne_zero.mpr (ne_of_gt hε_pos)) hi
    · have hball : zNeg ∈ Metric.ball m r₁ := by
        rw [Metric.mem_ball, hdist_neg]
        exact hε_r₁
      have hnot : zNeg ∉ otherEdges := hr₁ hball
      exact hnot (Set.mem_biUnion (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩) hi)
  refine ⟨hzPos_notMem, hzNeg_notMem, ?_⟩
  have hsplit : ∀ ζ : ℂ,
      polygonalWinding w ζ = Complex.arg ((w (i₀ + 1) - ζ) / (w i₀ - ζ)) + g ζ := by
    intro ζ
    rw [polygonalWinding_def]
    exact (Finset.add_sum_erase Finset.univ
      (fun i => Complex.arg ((w (i + 1) - ζ) / (w i - ζ))) (Finset.mem_univ i₀)).symm
  have hratio_pos := edge_ratio_midpoint_normal hne ε
  have hratio_neg := edge_ratio_midpoint_normal hne (-ε)
  have hden_pos : 0 < r ^ 2 + ε ^ 2 := by positivity
  have hsq_neg : ε ^ 2 - r ^ 2 < 0 := by nlinarith
  have harg_pos : Real.pi / 2 < Complex.arg ((w (i₀ + 1) - zPos) / (w i₀ - zPos)) := by
    apply pi_div_two_lt_arg_of_re_neg_im_pos
    · rw [show (w (i₀ + 1) - zPos) / (w i₀ - zPos) = _ from hratio_pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact div_neg_of_neg_of_pos hsq_neg hden_pos
    · rw [show (w (i₀ + 1) - zPos) / (w i₀ - zPos) = _ from hratio_pos]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      exact div_pos (by positivity) hden_pos
  have harg_neg : Complex.arg ((w (i₀ + 1) - zNeg) / (w i₀ - zNeg)) < -(Real.pi / 2) := by
    apply arg_lt_neg_pi_div_two_of_re_neg_im_neg
    · rw [hzNeg_eq, show (w (i₀ + 1) - (m + ((-ε : ℝ) : ℂ) * Complex.I * u)) /
        (w i₀ - (m + ((-ε : ℝ) : ℂ) * Complex.I * u)) = _ from hratio_neg]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, neg_sq]
      exact div_neg_of_neg_of_pos hsq_neg hden_pos
    · rw [hzNeg_eq, show (w (i₀ + 1) - (m + ((-ε : ℝ) : ℂ) * Complex.I * u)) /
        (w i₀ - (m + ((-ε : ℝ) : ℂ) * Complex.I * u)) = _ from hratio_neg]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, neg_sq]
      exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
  have hg_pos : |g zPos - g m| < Real.pi / 4 := by
    simpa [Real.dist_eq] using hr₂ (by rw [hdist_pos]; exact hε_r₂)
  have hg_neg : |g zNeg - g m| < Real.pi / 4 := by
    simpa [Real.dist_eq] using hr₂ (by rw [hdist_neg]; exact hε_r₂)
  have hg_diff : |g zPos - g zNeg| < Real.pi / 2 := by
    have htri : |g zPos - g zNeg| ≤ |g zPos - g m| + |g zNeg - g m| := by
      have h1 : g zPos - g zNeg = (g zPos - g m) - (g zNeg - g m) := by ring
      rw [h1]
      exact abs_sub _ _
    linarith
  have hgt : Real.pi / 2 < polygonalWinding w zPos - polygonalWinding w zNeg := by
    rw [hsplit zPos, hsplit zNeg]
    have hlow : -(Real.pi / 2) < g zPos - g zNeg := (abs_lt.mp hg_diff).1
    linarith
  have hpi_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  linarith


end Complex
end
end Unit55

section Unit56
-- PlaneEuler433.StraightLineEuler
/- Adapted for Lean 4.33.1 from formal-papers/PaperLib/Combinatorics/PlanarIncidence/StraightLineEuler.lean lines 1–815 (Apache-2.0). Trimmed unrelated results, redirected imports and switched to non-module layout. -/








/-!
# Euler's Formula for Straight-Line Planar Rotation Schemes

This module proves under standard Lean axioms that the canonical counterclockwise angular
`RotationScheme` (`SimpleGraph.geomCCWRotationScheme`) induced by any straight-line planar
drawing of a finite simple graph in `ℂ` is a genus-0 planar map
(`SimpleGraph.RotationScheme.IsPlanarMap`).

The proof proceeds by strong induction on the number of edges: deleting a bridge preserves
planarity algebraically, while deleting a chord uses a simple cycle in the edge-deleted graph,
edge-midpoint polygonal winding separation (`Complex.exists_pos_polygonalWinding_ne_across_edge`),
and compactly separated ε-offset facial paths to prove that the two darts of the deleted chord
belong to distinct facial cycles.

## Main results

* `SimpleGraph.isPlanarMap_geomCCWRotationScheme`: every straight-line planar drawing of a finite
  graph induces a genus-0 planar map.
-/

universe u

namespace SimpleGraph

section

private lemma finite_dart_u56 {V : Type u} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart ↦ d.toProd)
    (fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl)

private lemma pos_sub_ne_zero_u56 {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {u v : V} (huv : G.Adj u v) :
    pos v - pos u ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ huv.ne (((isStraightLinePlanarDrawing_iff G pos).mp hP).1 h).symm)

private noncomputable def dartArg_u56 {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℝ :=
  Complex.arg (pos d.snd - pos d.fst)

/-! ### Offset facial paths and Euler's formula -/

private noncomputable def unitVec {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℂ :=
  (pos d.snd - pos d.fst) / (‖pos d.snd - pos d.fst‖ : ℂ)

private lemma norm_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ‖unitVec pos d‖ = 1 := by
  have hne : pos d.snd - pos d.fst ≠ 0 := pos_sub_ne_zero_u56 hP d.adj
  have hpos : 0 < ‖pos d.snd - pos d.fst‖ := norm_pos_iff.mpr hne
  simp only [unitVec, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact div_self hpos.ne'

private lemma unitVec_symm {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) :
    unitVec pos d.symm = -unitVec pos d := by
  change (pos d.fst - pos d.snd) / (‖pos d.fst - pos d.snd‖ : ℂ) = -unitVec pos d
  simp only [unitVec]
  rw [show pos d.fst - pos d.snd = -(pos d.snd - pos d.fst) by ring, norm_neg, neg_div]

private lemma arg_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    Complex.arg (unitVec pos d) = dartArg_u56 pos d := by
  have hpos : 0 < ‖pos d.snd - pos d.fst‖ := norm_pos_iff.mpr (pos_sub_ne_zero_u56 hP d.adj)
  have hrew : unitVec pos d = ((‖pos d.snd - pos d.fst‖⁻¹ : ℝ) : ℂ) * (pos d.snd - pos d.fst) := by
    simp only [unitVec, Complex.ofReal_inv, div_eq_inv_mul]
  rw [hrew, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
  rfl

private lemma exp_arg_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    Complex.exp ((dartArg_u56 pos d : ℂ) * Complex.I) = unitVec pos d := by
  have h := Complex.norm_mul_exp_arg_mul_I (unitVec pos d)
  rw [norm_unitVec hP d, arg_unitVec hP d] at h
  simpa using h

private noncomputable def graphLocus {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) : Set ℂ :=
  Set.range pos ∪ ⋃ (d : G.Dart), segment ℝ (pos d.fst) (pos d.snd)

private noncomputable def rightMid {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (ε : ℝ) (d : G.Dart) : ℂ :=
  (pos d.fst + pos d.snd) / 2 - (ε : ℂ) * Complex.I * unitVec pos d

private lemma isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private lemma mem_segment_iff_openSegment_or_endpt {a b z : ℂ} :
    z ∈ segment ℝ a b ↔ z ∈ openSegment ℝ a b ∨ z = a ∨ z = b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    rcases eq_or_lt_of_le hs with rfl | hs'
    · right; right; simp [show t = 1 by linarith]
    · rcases eq_or_lt_of_le ht with rfl | ht'
      · right; left; simp [show s = 1 by linarith]
      · exact Or.inl ⟨s, t, hs', ht', hst, rfl⟩
  · rintro (h | h | h)
    · exact openSegment_subset_segment ℝ a b h
    · rw [h]; exact left_mem_segment ℝ a b
    · rw [h]; exact right_mem_segment ℝ a b

private lemma exists_pos_forall_of_finite {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i {a b : ℝ}, 0 < a → a ≤ b → P i b → P i a)
    (hex : ∀ i, ∃ δ > 0, P i δ) :
    ∃ δ > 0, ∀ i, P i δ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · set δ : ℝ := Finset.univ.inf' hne (fun i ↦ (hex i).choose)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr (fun i _ ↦ (hex i).choose_spec.1)
    refine ⟨δ, hδ_pos, fun i ↦ hmono i hδ_pos (Finset.inf'_le _ (Finset.mem_univ i))
      (hex i).choose_spec.2⟩
  · refine ⟨1, one_pos, fun i ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩

private lemma notMem_segment_of_not_endpt {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {v : V} {e : G.Dart}
    (hv1 : v ≠ e.fst) (hv2 : v ≠ e.snd) :
    pos v ∉ segment ℝ (pos e.fst) (pos e.snd) := by
  intro hmem
  rcases mem_segment_iff_openSegment_or_endpt.mp hmem with hopen | (h1 | h2)
  · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 e.adj v hopen
  · exact hv1 (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h1)
  · exact hv2 (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h2)

private lemma segment_eq_of_dart_edge_eq {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    {d e : G.Dart} (h : e.edge = d.edge) :
    segment ℝ (pos e.fst) (pos e.snd) = segment ℝ (pos d.fst) (pos d.snd) := by
  rcases (dart_edge_eq_iff e d).mp h with rfl | rfl
  · rfl
  · exact (segment_symm ℝ (pos d.fst) (pos d.snd)).symm

private lemma trimmed_subset_openSegment {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    {r : ℝ} (hr : 0 < r) {d : G.Dart} (hrL : 4 * r < ‖pos d.snd - pos d.fst‖) :
    segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d) (pos d.snd - (r : ℂ) * unitVec pos d) ⊆
      openSegment ℝ (pos d.fst) (pos d.snd) := by
  set L : ℝ := ‖pos d.snd - pos d.fst‖
  have hL : 0 < L := by linarith
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  set α : ℝ := r / L
  have hα0 : 0 < α := div_pos hr hL
  have hα1 : α < 1 / 4 := by rw [div_lt_iff₀ hL]; linarith
  intro z hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  set τ : ℝ := s * α + t * (1 - α)
  have hτ0 : 0 < τ := by nlinarith
  have hτ1 : τ < 1 := by nlinarith
  refine ⟨1 - τ, τ, sub_pos.mpr hτ1, hτ0, by ring, ?_⟩
  have hru : (r : ℂ) * unitVec pos d = (α : ℂ) * (pos d.snd - pos d.fst) := by
    change (r : ℂ) * ((pos d.snd - pos d.fst) / (L : ℂ)) =
      ((r / L : ℝ) : ℂ) * (pos d.snd - pos d.fst)
    rw [Complex.ofReal_div]
    field_simp [hLc]
  simp only [Complex.real_smul, hru, τ]
  push_cast
  have hsc : (s : ℂ) = 1 - (t : ℂ) := by
    have hstc : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination hstc
  rw [hsc]
  ring

private lemma im_sub_mul_conj_unitVec_of_mem_segment {a b z : ℂ}
    (hz : z ∈ segment ℝ a b) :
    ((z - a) * starRingEnd ℂ ((b - a) / (‖b - a‖ : ℂ))).im = 0 := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  have hza : s • a + t • b - a = (t : ℂ) * (b - a) := by
    simp only [Complex.real_smul]
    have hstc : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination a * hstc
  rw [hza, map_div₀, Complex.conj_ofReal, mul_div_assoc', mul_assoc, Complex.mul_conj]
  have hprod : (t : ℂ) * (Complex.normSq (b - a) : ℂ) / (‖b - a‖ : ℂ) =
      ((t * Complex.normSq (b - a) / ‖b - a‖ : ℝ) : ℂ) := by push_cast; ring
  rw [hprod, Complex.ofReal_im]

private lemma norm_mul_exp_arctan_mul_I {r ε : ℝ} (hr : 0 < r) :
    ((Real.sqrt (r ^ 2 + ε ^ 2) : ℝ) : ℂ) *
        Complex.exp ((Real.arctan (ε / r) : ℂ) * Complex.I) =
      (r : ℂ) + (ε : ℂ) * Complex.I := by
  have hsq_pos : 0 < 1 + (ε / r) ^ 2 := by positivity
  have hsqrt : Real.sqrt (r ^ 2 + ε ^ 2) = r * Real.sqrt (1 + (ε / r) ^ 2) := by
    calc
      Real.sqrt (r ^ 2 + ε ^ 2) = Real.sqrt (r ^ 2 * (1 + (ε / r) ^ 2)) := by
        congr 1; field_simp [hr.ne']
      _ = Real.sqrt (r ^ 2) * Real.sqrt (1 + (ε / r) ^ 2) := Real.sqrt_mul (sq_nonneg r) _
      _ = r * Real.sqrt (1 + (ε / r) ^ 2) := by rw [Real.sqrt_sq hr.le]
  have hsne : Real.sqrt (1 + (ε / r) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan, hsqrt]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    field_simp [hsne]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    field_simp [hsne, hr.ne']

private lemma exists_geom_sep_radius {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) :
    ∃ r > 0,
      (∀ d : G.Dart, 4 * r < ‖pos d.snd - pos d.fst‖) ∧
      (∀ u v : V, u ≠ v → 2 * r < ‖pos u - pos v‖) ∧
      (∀ v : V, ∀ e : G.Dart, v ≠ e.fst → v ≠ e.snd →
        ∀ z ∈ segment ℝ (pos e.fst) (pos e.snd), 2 * r < ‖z - pos v‖) := by
  have : Finite G.Dart := finite_dart_u56 G
  have hr_len : ∃ r₁ > 0, ∀ d : G.Dart, 4 * r₁ < ‖pos d.snd - pos d.fst‖ :=
    exists_pos_forall_of_finite (fun _ _ _ _ hle h ↦ by linarith) fun d ↦
      ⟨‖pos d.snd - pos d.fst‖ / 5,
        div_pos (norm_pos_iff.mpr (pos_sub_ne_zero_u56 hP d.adj)) (by norm_num),
        by linarith [norm_pos_iff.mpr (pos_sub_ne_zero_u56 hP d.adj)]⟩
  have hr_vert : ∃ r₂ > 0, ∀ p : V × V, p.1 ≠ p.2 → 2 * r₂ < ‖pos p.1 - pos p.2‖ :=
    exists_pos_forall_of_finite (fun _ _ _ _ hle h hne ↦ lt_of_le_of_lt (by linarith) (h hne))
      fun p ↦ by
        by_cases hne : p.1 ≠ p.2
        · have hpos : 0 < ‖pos p.1 - pos p.2‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦
              hne (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h)))
          exact ⟨‖pos p.1 - pos p.2‖ / 3, by linarith, fun _ ↦ by linarith⟩
        · exact ⟨1, one_pos, fun h ↦ absurd h hne⟩
  have hr_seg : ∃ r₃ > 0, ∀ p : V × G.Dart, p.1 ≠ p.2.fst → p.1 ≠ p.2.snd →
      ∀ z ∈ segment ℝ (pos p.2.fst) (pos p.2.snd), 2 * r₃ < ‖z - pos p.1‖ :=
    exists_pos_forall_of_finite
      (fun _ _ _ _ hle h h1 h2 z hz ↦ lt_of_le_of_lt (by linarith) (h h1 h2 z hz)) fun p ↦ by
        by_cases h : p.1 ≠ p.2.fst ∧ p.1 ≠ p.2.snd
        · have hnot : pos p.1 ∈ (segment ℝ (pos p.2.fst) (pos p.2.snd))ᶜ :=
            notMem_segment_of_not_endpt hP h.1 h.2
          have hopen : IsOpen (segment ℝ (pos p.2.fst) (pos p.2.snd))ᶜ :=
            (isCompact_segment_complex _ _).isClosed.isOpen_compl
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (pos p.1) hnot
          refine ⟨δ / 3, by linarith, fun _ _ z hz ↦ ?_⟩
          have hge : δ ≤ Dist.dist z (pos p.1) := by
            by_contra hlt
            exact hball (Metric.mem_ball.mpr (lt_of_not_ge hlt)) hz
          rw [dist_eq_norm] at hge
          linarith
        · exact ⟨1, one_pos, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  obtain ⟨r₁, hr₁, hlen⟩ := hr_len
  obtain ⟨r₂, hr₂, hvert⟩ := hr_vert
  obtain ⟨r₃, hr₃, hseg⟩ := hr_seg
  refine ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, fun d ↦ ?_, fun u v hne ↦ ?_,
    fun v e h1 h2 z hz ↦ ?_⟩
  · linarith [min_le_left (min r₁ r₂) r₃, min_le_left r₁ r₂, hlen d]
  · linarith [min_le_left (min r₁ r₂) r₃, min_le_right r₁ r₂, hvert (u, v) hne]
  · linarith [min_le_right (min r₁ r₂) r₃, hseg (v, e) h1 h2 z hz]

private lemma exists_trimmed_off_graphLocus {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {r : ℝ} (hr : 0 < r) (hr_len : ∀ d : G.Dart, 4 * r < ‖pos d.snd - pos d.fst‖) :
    ∃ δ_trim > 0, ∀ {ε : ℝ}, 0 < ε → ε < δ_trim → ∀ d : G.Dart,
      ∀ p ∈ segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d)
          (pos d.snd - (r : ℂ) * unitVec pos d),
        p - (ε : ℂ) * Complex.I * unitVec pos d ∉ graphLocus G pos := by
  have : Finite G.Dart := finite_dart_u56 G
  let T : G.Dart → Set ℂ := fun d ↦
    segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d) (pos d.snd - (r : ℂ) * unitVec pos d)
  let Kother : G.Dart → Set ℂ := fun d ↦
    Set.range pos ∪ ⋃ (e : G.Dart) (_ : e.edge ≠ d.edge), segment ℝ (pos e.fst) (pos e.snd)
  have hδ_trim_ex : ∃ δ_trim > 0, ∀ d : G.Dart, Metric.thickening δ_trim (T d) ⊆ (Kother d)ᶜ :=
    exists_pos_forall_of_finite
      (fun d _ _ _ hle h z hz ↦ h (Metric.thickening_mono hle (T d) hz)) fun d ↦ by
        have hK_closed : IsClosed (Kother d) := by
          refine IsClosed.union (Set.finite_range pos).isClosed ?_
          exact isClosed_iUnion_of_finite fun e ↦
            isClosed_iUnion_of_finite fun _ ↦ (isCompact_segment_complex _ _).isClosed
        have hsub : T d ⊆ (Kother d)ᶜ := by
          intro z hz hmem
          have hz_open : z ∈ openSegment ℝ (pos d.fst) (pos d.snd) :=
            trimmed_subset_openSegment hr (hr_len d) hz
          rcases hmem with ⟨v, rfl⟩ | hbi
          · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj v hz_open
          · simp only [Set.mem_iUnion] at hbi
            obtain ⟨e, hene, hze⟩ := hbi
            rcases mem_segment_iff_openSegment_or_endpt.mp hze with hze_open | (rfl | rfl)
            · exact Set.disjoint_left.mp
                (((isStraightLinePlanarDrawing_iff _ _).mp hP).2.2 d.adj e.adj hene.symm)
                hz_open hze_open
            · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj e.fst hz_open
            · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj e.snd hz_open
        exact (isCompact_segment_complex _ _).exists_thickening_subset_open
          hK_closed.isOpen_compl hsub
  obtain ⟨δ_trim, hδ_trim, htrim_thick⟩ := hδ_trim_ex
  refine ⟨δ_trim, hδ_trim, fun {ε} hε hεδ d p hp hmem ↦ ?_⟩
  have hp_open : p ∈ openSegment ℝ (pos d.fst) (pos d.snd) :=
    trimmed_subset_openSegment hr (hr_len d) hp
  set z : ℂ := p - (ε : ℂ) * Complex.I * unitVec pos d
  have hdist : Dist.dist z p < δ_trim := by
    rw [dist_eq_norm]
    have hsub : z - p = -((ε : ℂ) * Complex.I * unitVec pos d) := by simp only [z]; ring
    rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le,
      Complex.norm_I, norm_unitVec hP d, mul_one, mul_one]
    exact hεδ
  have hz_notK : z ∉ Kother d :=
    htrim_thick d (Metric.mem_thickening_iff.mpr ⟨p, hp, hdist⟩)
  rcases hmem with hv | hseg_u
  · exact hz_notK (Or.inl hv)
  · simp only [Set.mem_iUnion] at hseg_u
    obtain ⟨e, hze⟩ := hseg_u
    by_cases heq : e.edge = d.edge
    · rw [segment_eq_of_dart_edge_eq heq] at hze
      have him0 : ((z - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = 0 :=
        im_sub_mul_conj_unitVec_of_mem_segment hze
      have hp_seg : p ∈ segment ℝ (pos d.fst) (pos d.snd) :=
        openSegment_subset_segment _ _ _ hp_open
      have him_p : ((p - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = 0 :=
        im_sub_mul_conj_unitVec_of_mem_segment hp_seg
      have him_z : ((z - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = -ε := by
        have hexp : (z - pos d.fst) * starRingEnd ℂ (unitVec pos d) =
            (p - pos d.fst) * starRingEnd ℂ (unitVec pos d) -
              (ε : ℂ) * Complex.I * (unitVec pos d * starRingEnd ℂ (unitVec pos d)) := by
          simp only [z]; ring
        have huu : unitVec pos d * starRingEnd ℂ (unitVec pos d) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitVec hP d]
          norm_num
        rw [hexp, huu, mul_one, Complex.sub_im, him_p, zero_sub, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      linarith
    · exact hz_notK (Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heq, hze⟩⟩))

private lemma arc_point_notMem_graphLocus {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {r R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 2 * r)
    (hr_vert : ∀ u v : V, u ≠ v → 2 * r < ‖pos u - pos v‖)
    (hr_seg : ∀ v : V, ∀ e : G.Dart, v ≠ e.fst → v ≠ e.snd →
      ∀ z ∈ segment ℝ (pos e.fst) (pos e.snd), 2 * r < ‖z - pos v‖)
    (d : G.Dart) {φ : ℝ}
    (hφ_lo : dartArg_u56 pos d.symm < φ)
    (hφ_hi : φ < dartArg_u56 pos d.symm +
      (if dartArg_u56 pos d.symm < dartArg_u56 pos ((geomCCWRotationScheme G pos hP).facePerm d)
       then dartArg_u56 pos ((geomCCWRotationScheme G pos hP).facePerm d) - dartArg_u56 pos d.symm
       else dartArg_u56 pos ((geomCCWRotationScheme G pos hP).facePerm d) + 2 * Real.pi -
         dartArg_u56 pos d.symm)) :
    pos d.snd + (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∉ graphLocus G pos := by
  set R := geomCCWRotationScheme G pos hP
  set d' : G.Dart := R.facePerm d
  set b : ℂ := pos d.snd
  set z : ℂ := b + (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hd'fst : d'.fst = d.snd := R.fst_facePerm d
  have hnorm_z : ‖z - b‖ = R₀ := by
    simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR₀_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  rintro (⟨v, hv⟩ | hseg_u)
  · by_cases hvb : v = d.snd
    · subst hvb
      have : ‖z - b‖ = 0 := by simp [← hv, b]
      linarith
    · have hlt := hr_vert v d.snd hvb
      rw [← hv] at hnorm_z
      linarith
  · simp only [Set.mem_iUnion] at hseg_u
    obtain ⟨e, hze⟩ := hseg_u
    by_cases hinc : d.snd = e.fst ∨ d.snd = e.snd
    · have hex_out : ∃ e' : G.Dart, e'.fst = d.snd ∧ z ∈ segment ℝ b (pos e'.snd) := by
        rcases hinc with h1 | h2
        · exact ⟨e, h1.symm, by simpa [b, h1] using hze⟩
        · exact ⟨e.symm, h2.symm, by rw [segment_symm] at hze; simpa [b, h2] using hze⟩
      obtain ⟨e', he'fst, hze'⟩ := hex_out
      obtain ⟨s, u, _, hu, hsu, hcomb⟩ := hze'
      have hu_pos : 0 < u := by
        refine lt_of_le_of_ne hu (fun hu0 ↦ ?_)
        have hs1 : s = 1 := by linarith
        have hzb : z = b := by rw [← hcomb, hs1, ← hu0]; simp
        rw [hzb, sub_self, norm_zero] at hnorm_z
        linarith
      have hzb_eq : z - b = ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * unitVec pos e' := by
        have hL_pos : 0 < ‖pos e'.snd - pos e'.fst‖ :=
          norm_pos_iff.mpr (pos_sub_ne_zero_u56 hP e'.adj)
        have hLb : (‖pos e'.snd - b‖ : ℂ) ≠ 0 := by
          have : ‖pos e'.snd - b‖ = ‖pos e'.snd - pos e'.fst‖ := by simp [b, he'fst]
          rw [this]
          exact Complex.ofReal_ne_zero.mpr hL_pos.ne'
        have hsub : z - b = (u : ℂ) * (pos e'.snd - b) := by
          rw [← hcomb]
          simp only [Complex.real_smul]
          have hsuc : (s : ℂ) + (u : ℂ) = 1 := by exact_mod_cast hsu
          linear_combination b * hsuc
        rw [hsub, unitVec, he'fst]
        change (u : ℂ) * (pos e'.snd - b) =
          ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * ((pos e'.snd - b) / (‖pos e'.snd - b‖ : ℂ))
        push_cast
        field_simp [hLb]
      have hnorm_u : u * ‖pos e'.snd - b‖ = R₀ := by
        have h1 := congrArg norm hzb_eq
        rw [hnorm_z, norm_mul, Complex.norm_real, norm_unitVec hP e', mul_one,
          Real.norm_of_nonneg (mul_nonneg hu_pos.le (norm_nonneg _))] at h1
        exact h1.symm
      have hexp_eq : Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp ((dartArg_u56 pos e' : ℂ) * Complex.I) := by
        rw [exp_arg_unitVec hP e']
        have h1 : (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = (R₀ : ℂ) * unitVec pos e' := by
          calc
            (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = z - b := by simp only [z]; ring
            _ = ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * unitVec pos e' := hzb_eq
            _ = (R₀ : ℂ) * unitVec pos e' := by rw [hnorm_u]
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne') h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hφ_eq : φ = dartArg_u56 pos e' + (k : ℝ) * (2 * Real.pi) := by
        have hk' : ((φ - dartArg_u56 pos e' - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast at hk ⊢
          linear_combination hk
        have hzero : φ - dartArg_u56 pos e' - (k : ℝ) * (2 * Real.pi) = 0 :=
          Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero)
        linarith
      set θ₁ : ℝ := dartArg_u56 pos d.symm
      set θ₂ : ℝ := dartArg_u56 pos d'
      set θe : ℝ := dartArg_u56 pos e'
      have hchar := geomCCWRotationScheme_rot_characterization G pos hP d.symm
      have hadj_e' : G.Adj d.symm.fst e'.snd := by simpa [he'fst] using e'.adj
      have harg_e' : Complex.arg (pos e'.snd - pos d.symm.fst) = θe := by
        simp [θe, dartArg_u56, he'fst]
      have harg_d' : Complex.arg (pos (R.rot d.symm).snd - pos d.symm.fst) = θ₂ := by
        change Complex.arg (pos d'.snd - pos d.snd) = dartArg_u56 pos d'
        simp [dartArg_u56, hd'fst]
      have hchar1 : θ₁ < θ₂ → ¬ (θ₁ < θe ∧ θe < θ₂) := fun hlt ↦ by
        have h := hchar.1 (by rwa [harg_d']) e'.snd hadj_e'
        rwa [harg_e', harg_d'] at h
      have hchar2 : θ₂ ≤ θ₁ → ¬ (θ₁ < θe ∨ θe < θ₂) := fun hle ↦ by
        have h := hchar.2 (by rwa [harg_d']) e'.snd hadj_e'
        rwa [harg_e', harg_d'] at h
      have hθe_lo : -Real.pi < θe := Complex.neg_pi_lt_arg _
      have hθe_hi : θe ≤ Real.pi := Complex.arg_le_pi _
      have hθ₁_lo : -Real.pi < θ₁ := Complex.neg_pi_lt_arg _
      have hθ₁_hi : θ₁ ≤ Real.pi := Complex.arg_le_pi _
      have hθ₂_lo : -Real.pi < θ₂ := Complex.neg_pi_lt_arg _
      have hθ₂_hi : θ₂ ≤ Real.pi := Complex.arg_le_pi _
      have hpi : 0 < Real.pi := Real.pi_pos
      by_cases h12 : θ₁ < θ₂
      · simp only [h12, ↓reduceIte] at hφ_hi
        have hk_lt : (k : ℝ) < 1 := by
          have : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
          nlinarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by
          have : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
          nlinarith
        have hk0 : k = 0 := by
          have h1 : k < 1 := by exact_mod_cast hk_lt
          have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          omega
        subst hk0
        simp only [Int.cast_zero, zero_mul, add_zero] at hφ_eq
        exact hchar1 h12 ⟨by linarith, by linarith⟩
      · simp only [h12, ↓reduceIte] at hφ_hi
        have h21 : θ₂ ≤ θ₁ := le_of_not_gt h12
        have hk_lt : (k : ℝ) < 2 := by
          have : (k : ℝ) * (2 * Real.pi) < 4 * Real.pi := by linarith
          nlinarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by
          have : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
          nlinarith
        have hk_cases : k = 0 ∨ k = 1 := by
          have h1 : k < 2 := by exact_mod_cast hk_lt
          have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          omega
        rcases hk_cases with rfl | rfl
        · simp only [Int.cast_zero, zero_mul, add_zero] at hφ_eq
          exact hchar2 h21 (Or.inl (by linarith))
        · simp only [Int.cast_one, one_mul] at hφ_eq
          exact hchar2 h21 (Or.inr (by linarith))
    · push Not at hinc
      have hgt := hr_seg d.snd e hinc.1 hinc.2 z hze
      linarith

private lemma exists_offset_facial_paths {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    let R := geomCCWRotationScheme G pos hP
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : G.Dart,
      ∃ γ : _root_.Path (rightMid pos ε d) (rightMid pos ε (R.facePerm d)),
        ∀ t, γ t ∉ graphLocus G pos := by
  intro R
  have : Finite G.Dart := finite_dart_u56 G
  obtain ⟨r, hr_pos, hr_len, hr_vert, hr_seg⟩ := exists_geom_sep_radius hP
  obtain ⟨δ_trim, hδ_trim, hoff_trim⟩ := exists_trimmed_off_graphLocus hP hr_pos hr_len
  let Δ : G.Dart → ℝ := fun d ↦
    let θ₁ := dartArg_u56 pos d.symm
    let θ₂ := dartArg_u56 pos (R.facePerm d)
    if θ₁ < θ₂ then θ₂ - θ₁ else θ₂ + 2 * Real.pi - θ₁
  have hΔ_pos : ∀ d : G.Dart, 0 < Δ d := fun d ↦ by
    dsimp only [Δ]
    split_ifs with h
    · linarith
    · have h1 : dartArg_u56 pos d.symm ≤ Real.pi := Complex.arg_le_pi _
      have h2 : -Real.pi < dartArg_u56 pos (R.facePerm d) := Complex.neg_pi_lt_arg _
      linarith
  have hθ_ex : ∃ θ_min > 0, θ_min < Real.pi / 2 ∧ ∀ d : G.Dart, 2 * θ_min < Δ d := by
    obtain ⟨θ₀, hθ₀, hgap⟩ := exists_pos_forall_of_finite (P := fun d θ ↦ 2 * θ < Δ d)
      (fun _ _ _ _ hle h ↦ lt_of_le_of_lt (by linarith) h)
      (fun d ↦ ⟨Δ d / 3, by linarith [hΔ_pos d], by linarith [hΔ_pos d]⟩)
    refine ⟨min θ₀ (Real.pi / 4), lt_min hθ₀ (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),
      fun d ↦ lt_of_le_of_lt (by linarith [min_le_left θ₀ (Real.pi / 4)]) (hgap d)⟩
  obtain ⟨θ_min, hθ_pos, hθ_lt_half_pi, hθ_gap⟩ := hθ_ex
  have htan_pos : 0 < Real.tan θ_min := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt_half_pi
  set ε₀ : ℝ := min (min δ_trim r) (r * Real.tan θ_min)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hδ_trim hr_pos) (mul_pos hr_pos htan_pos)
  refine ⟨ε₀, hε₀_pos, fun ε hε hε₀ d ↦ ?_⟩
  have hε_trim : ε < δ_trim := lt_of_lt_of_le hε₀ ((min_le_left _ _).trans (min_le_left _ _))
  have hε_r : ε < r := lt_of_lt_of_le hε₀ ((min_le_left _ _).trans (min_le_right _ _))
  have hε_tan : ε < r * Real.tan θ_min := lt_of_lt_of_le hε₀ (min_le_right _ _)
  let d' : G.Dart := R.facePerm d
  have hd'fst : d'.fst = d.snd := R.fst_facePerm d
  have hmid_mem_T : ∀ e : G.Dart,
      (pos e.fst + pos e.snd) / 2 ∈
        segment ℝ (pos e.fst + (r : ℂ) * unitVec pos e)
          (pos e.snd - (r : ℂ) * unitVec pos e) := fun e ↦ by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  set p1_end : ℂ := (pos d.snd - (r : ℂ) * unitVec pos d) - (ε : ℂ) * Complex.I * unitVec pos d
  let γ₁ : _root_.Path (rightMid pos ε d) p1_end :=
    { toFun := fun t ↦
        ((1 - (t : ℝ)) • ((pos d.fst + pos d.snd) / 2) +
          (t : ℝ) • (pos d.snd - (r : ℂ) * unitVec pos d)) -
          (ε : ℂ) * Complex.I * unitVec pos d
      continuous_toFun := by fun_prop
      source' := by simp [rightMid]
      target' := by simp [p1_end] }
  have hγ₁_off : ∀ t, γ₁ t ∉ graphLocus G pos := fun t ↦
    hoff_trim hε hε_trim d _ ((convex_segment _ _) (hmid_mem_T d) (right_mem_segment ℝ _ _)
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  set p3_start : ℂ := (pos d'.fst + (r : ℂ) * unitVec pos d') - (ε : ℂ) * Complex.I * unitVec pos d'
  let γ₃ : _root_.Path p3_start (rightMid pos ε d') :=
    { toFun := fun t ↦
        ((1 - (t : ℝ)) • (pos d'.fst + (r : ℂ) * unitVec pos d') +
          (t : ℝ) • ((pos d'.fst + pos d'.snd) / 2)) -
          (ε : ℂ) * Complex.I * unitVec pos d'
      continuous_toFun := by fun_prop
      source' := by simp [p3_start]
      target' := by simp [rightMid] }
  have hγ₃_off : ∀ t, γ₃ t ∉ graphLocus G pos := fun t ↦
    hoff_trim hε hε_trim d' _ ((convex_segment _ _) (left_mem_segment ℝ _ _) (hmid_mem_T d')
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  set b : ℂ := pos d.snd
  set R₀ : ℝ := Real.sqrt (r ^ 2 + ε ^ 2)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by positivity)
  have hR₀_lt : R₀ < 2 * r := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
  set α : ℝ := Real.arctan (ε / r)
  have hα_pos : 0 < α := by
    simpa [α, Real.arctan_zero] using Real.arctan_strictMono (div_pos hε hr_pos)
  have hα_lt : α < θ_min := by
    have hdiv : ε / r < Real.tan θ_min := (div_lt_iff₀ hr_pos).mpr (by linarith)
    calc
      α < Real.arctan (Real.tan θ_min) := Real.arctan_strictMono hdiv
      _ = θ_min := Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt_half_pi
  set θ₁ : ℝ := dartArg_u56 pos d.symm
  set φ₁ : ℝ := θ₁ + α
  set φ₂ : ℝ := θ₁ + Δ d - α
  have hφ_lt : φ₁ < φ₂ := by linarith [hθ_gap d]
  have hexp_Δ : Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) = unitVec pos d' := by
    dsimp only [Δ, θ₁]
    split_ifs with hlt
    · have : dartArg_u56 pos d.symm + (dartArg_u56 pos d' - dartArg_u56 pos d.symm) = dartArg_u56 pos d' := by ring
      rw [this]; exact exp_arg_unitVec hP d'
    · have : dartArg_u56 pos d.symm + (dartArg_u56 pos d' + 2 * Real.pi - dartArg_u56 pos d.symm) =
          dartArg_u56 pos d' + 2 * Real.pi := by ring
      rw [this, Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simp [Complex.ofReal_mul]
      rw [h2pi, mul_one]
      exact exp_arg_unitVec hP d'
  let γ₂ : _root_.Path p1_end p3_start :=
    { toFun := fun t ↦
        b + (R₀ : ℂ) * Complex.exp (((φ₁ + (t : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by
        change b + (R₀ : ℂ) * Complex.exp (((φ₁ + (0 : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I) =
          p1_end
        rw [zero_mul, add_zero]
        simp only [φ₁, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h1 : (R₀ : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) *
            Complex.exp ((α : ℂ) * Complex.I)) =
            ((R₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
              Complex.exp ((θ₁ : ℂ) * Complex.I) := by ring
        rw [h1, norm_mul_exp_arctan_mul_I hr_pos, exp_arg_unitVec hP d.symm, unitVec_symm]
        simp only [p1_end, b]; ring
      target' := by
        change b + (R₀ : ℂ) * Complex.exp (((φ₁ + (1 : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I) =
          p3_start
        have hsub_eq : φ₁ + (1 : ℝ) * (φ₂ - φ₁) = (θ₁ + Δ d) + (-α) := by
          simp only [φ₁, φ₂]; ring
        rw [hsub_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h1 : (R₀ : ℂ) * (Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) =
            ((R₀ : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) := by ring
        have hneg_α : (R₀ : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) - (ε : ℂ) * Complex.I := by
          have hsq : Real.sqrt (r ^ 2 + (-ε) ^ 2) = R₀ := by simp [R₀]
          have h := norm_mul_exp_arctan_mul_I (ε := -ε) hr_pos
          rw [hsq, neg_div, Real.arctan_neg] at h
          simpa [α, sub_eq_add_neg] using h
        rw [h1, hneg_α, hexp_Δ]
        simp only [p3_start, b, hd'fst]; ring }
  have hγ₂_off : ∀ t, γ₂ t ∉ graphLocus G pos := fun t ↦
    arc_point_notMem_graphLocus hP hR₀_pos hR₀_lt hr_vert hr_seg d
      (by
        have hlo : φ₁ ≤ φ₁ + (t : ℝ) * (φ₂ - φ₁) := by nlinarith [t.2.1, hφ_lt]
        change θ₁ < _
        linarith)
      (by
        have hhi : φ₁ + (t : ℝ) * (φ₂ - φ₁) ≤ φ₂ := by nlinarith [t.2.2, hφ_lt]
        change _ < θ₁ + Δ d
        linarith)
  refine ⟨(γ₁.trans γ₂).trans γ₃, fun t ↦ ?_⟩
  simp only [_root_.Path.trans_apply]
  split_ifs
  · exact hγ₁_off _
  · exact hγ₂_off _
  · exact hγ₃_off _

private lemma isPlanarMap_of_deleteEdgeDart_bridge {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (d₁ : G.Dart)
    (hP : (R.deleteEdgeDart d₁).IsPlanarMap)
    (hbr : ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    R.IsPlanarMap := by
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := (R.faceCount_deleteEdgeDart d₁).1 (R.sameCycle_of_not_reachable_deleteEdge d₁ hbr)
  have hC := (compCount_deleteEdgeDart d₁).2 hbr
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card V : ℤ) - (Nat.card (G.deleteEdges {d₁.edge}).edgeSet : ℤ) +
      ((R.deleteEdgeDart d₁).faceCount : ℤ) =
    2 * (compCount (G.deleteEdges {d₁.edge}) : ℤ) at hP
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
    2 * (compCount G : ℤ)
  omega

private lemma isPlanarMap_of_deleteEdgeDart_chord {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (d₁ : G.Dart)
    (hP : (R.deleteEdgeDart d₁).IsPlanarMap)
    (hreach : (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd)
    (hnot : ¬ R.facePerm.SameCycle d₁ d₁.symm) :
    R.IsPlanarMap := by
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := (R.faceCount_deleteEdgeDart d₁).2 hnot
  have hC := (compCount_deleteEdgeDart d₁).1 hreach
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card V : ℤ) - (Nat.card (G.deleteEdges {d₁.edge}).edgeSet : ℤ) +
      ((R.deleteEdgeDart d₁).faceCount : ℤ) =
    2 * (compCount (G.deleteEdges {d₁.edge}) : ℤ) at hP
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
    2 * (compCount G : ℤ)
  omega

private lemma not_sameCycle_facePerm_of_reachable_deleteEdge {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d₁ : G.Dart)
    (hreach : (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    ¬ (geomCCWRotationScheme G pos hP).facePerm.SameCycle d₁ d₁.symm := by
  set R := geomCCWRotationScheme G pos hP
  set H := G.deleteEdges {d₁.edge}
  obtain ⟨p, _⟩ := hreach.exists_isPath
  have hlen_ge : 2 ≤ p.length := by
    by_contra hlt
    have hcases : p.length = 0 ∨ p.length = 1 := by omega
    rcases hcases with h0 | h1
    · have heq : d₁.fst = d₁.snd := by
        have h1 := p.getVert_zero
        have h2 := p.getVert_length
        rw [h0] at h2
        exact h1.symm.trans h2
      exact d₁.adj.ne heq
    · have hadj : H.Adj d₁.fst d₁.snd := by
        have h := p.adj_getVert_succ (show 0 < p.length by omega)
        rw [p.getVert_zero, show (0 + 1 : ℕ) = p.length by omega, p.getVert_length] at h
        exact h
      exact (deleteEdges_adj.mp hadj).2 (Set.mem_singleton _)
  set k : ℕ := p.length + 1
  have : NeZero k := ⟨by omega⟩
  let vSeq : Fin k → V := fun i ↦ p.getVert i.val
  let w : Fin k → ℂ := fun i ↦ pos (vSeq i)
  let i₀ : Fin k := ⟨p.length, Nat.lt_succ_self _⟩
  have hi₀_succ : i₀ + 1 = 0 := by
    ext
    simp [i₀, Fin.val_add, k]
  have hw_i₀ : w i₀ = pos d₁.snd := by
    simp [w, vSeq, i₀, p.getVert_length]
  have hw_i₀_succ : w (i₀ + 1) = pos d₁.fst := by
    simp [hi₀_succ, w, vSeq, p.getVert_zero]
  have hedge_H : ∀ i : Fin k, i ≠ i₀ → H.Adj (vSeq i) (vSeq (i + 1)) := by
    intro i hi
    have hilt : i.val < p.length := by
      have hle : i.val ≤ p.length := Nat.lt_succ_iff.mp i.isLt
      exact lt_of_le_of_ne hle (fun heq ↦ hi (Fin.ext heq))
    have hval : (i + 1).val = i.val + 1 := by
      have hk1 : 1 < k := by omega
      have h1 : (1 : Fin k).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hk1
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
    change H.Adj (p.getVert i.val) (p.getVert (i + 1).val)
    rw [hval]
    exact p.adj_getVert_succ hilt
  have hpoly_sub : Complex.polygonLocus w ⊆ graphLocus G pos := by
    intro z hz
    obtain ⟨i, hzi⟩ := (Complex.mem_polygonLocus_iff w).mp hz
    refine Or.inr (Set.mem_iUnion.mpr ?_)
    by_cases hi : i = i₀
    · subst hi
      rw [hw_i₀, hw_i₀_succ] at hzi
      exact ⟨d₁.symm, hzi⟩
    · have hadj : G.Adj (vSeq i) (vSeq (i + 1)) :=
        SimpleGraph.deleteEdges_le {d₁.edge} (hedge_H i hi)
      exact ⟨⟨(vSeq i, vSeq (i + 1)), hadj⟩, hzi⟩
  have hmid : ∀ i : Fin k, i ≠ i₀ →
      (w i₀ + w (i₀ + 1)) / 2 ∉ segment ℝ (w i) (w (i + 1)) := by
    intro i hi hmem
    have hHadj := hedge_H i hi
    have hGadj : G.Adj (vSeq i) (vSeq (i + 1)) := (deleteEdges_adj.mp hHadj).1
    have hedgene : s(vSeq i, vSeq (i + 1)) ≠ d₁.edge := by
      simpa using (deleteEdges_adj.mp hHadj).2
    have hmid_open : (w i₀ + w (i₀ + 1)) / 2 ∈ openSegment ℝ (pos d₁.fst) (pos d₁.snd) := by
      rw [hw_i₀, hw_i₀_succ]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rcases mem_segment_iff_openSegment_or_endpt.mp hmem with hopen | (h1 | h2)
    · exact Set.disjoint_left.mp
        (((isStraightLinePlanarDrawing_iff _ _).mp hP).2.2 d₁.adj hGadj hedgene.symm)
        hmid_open hopen
    · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d₁.adj (vSeq i)
        (by change w i ∈ _; rw [← h1]; exact hmid_open)
    · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d₁.adj (vSeq (i + 1))
        (by change w (i + 1) ∈ _; rw [← h2]; exact hmid_open)
  have hne_i₀ : w i₀ ≠ w (i₀ + 1) := by
    rw [hw_i₀, hw_i₀_succ]
    exact fun h ↦ d₁.adj.ne.symm (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h)
  obtain ⟨δ₁, hδ₁, hsep⟩ := Complex.exists_pos_polygonalWinding_ne_across_edge w i₀ hne_i₀ hmid
  obtain ⟨ε₀, hε₀, hpaths⟩ := exists_offset_facial_paths G pos hP
  set ε : ℝ := min (δ₁ / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ₁) (half_pos hε₀)
  have hε_lt₁ : ε < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hε_lt₀ : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)
  have hwind_step : ∀ d : G.Dart,
      Complex.polygonalWinding w (rightMid pos ε (R.facePerm d)) =
        Complex.polygonalWinding w (rightMid pos ε d) := fun d ↦ by
    obtain ⟨γ, hγ⟩ := hpaths ε hε_pos hε_lt₀ d
    exact (Complex.polygonalWinding_eq_of_path w γ (fun t ht ↦ hγ t (hpoly_sub ht))).symm
  have hwind_zpow : ∀ n : ℤ,
      Complex.polygonalWinding w (rightMid pos ε ((R.facePerm ^ n) d₁)) =
        Complex.polygonalWinding w (rightMid pos ε d₁) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, hwind_step, ih]
    | pred k ih =>
      have hback : R.facePerm ((R.facePerm ^ (-(k : ℤ) - 1)) d₁) =
        (R.facePerm ^ (-(k : ℤ))) d₁ := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      rw [← hwind_step ((R.facePerm ^ (-(k : ℤ) - 1)) d₁), hback, ih]
  intro hsc
  obtain ⟨n, hn⟩ := hsc
  have heq : Complex.polygonalWinding w (rightMid pos ε d₁.symm) =
      Complex.polygonalWinding w (rightMid pos ε d₁) := by
    rw [← hn]; exact hwind_zpow n
  have hne := (hsep ε hε_pos hε_lt₁).2.2
  have hzPos : (w i₀ + w (i₀ + 1)) / 2 + (ε : ℂ) * Complex.I *
      ((w (i₀ + 1) - w i₀) / (‖w (i₀ + 1) - w i₀‖ : ℂ)) = rightMid pos ε d₁ := by
    rw [hw_i₀, hw_i₀_succ]
    have hu : (pos d₁.fst - pos d₁.snd) / (‖pos d₁.fst - pos d₁.snd‖ : ℂ) = -unitVec pos d₁ := by
      simpa [unitVec] using unitVec_symm pos d₁
    rw [hu]
    simp only [rightMid]; ring
  have hzNeg : (w i₀ + w (i₀ + 1)) / 2 - (ε : ℂ) * Complex.I *
      ((w (i₀ + 1) - w i₀) / (‖w (i₀ + 1) - w i₀‖ : ℂ)) = rightMid pos ε d₁.symm := by
    rw [hw_i₀, hw_i₀_succ]
    rfl
  rw [hzPos, hzNeg] at hne
  exact hne heq.symm

/-- Euler's formula for straight-line planar drawings: the canonical counterclockwise angular
rotation scheme of any finite straight-line planar graph in `ℂ` is a genus-0 planar map. -/
theorem isPlanarMap_geomCCWRotationScheme {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    (geomCCWRotationScheme G pos hP).IsPlanarMap := by
  suffices h : ∀ n : ℕ, ∀ (G : SimpleGraph V) (hP : G.IsStraightLinePlanarDrawing pos),
      Nat.card G.edgeSet = n → (geomCCWRotationScheme G pos hP).IsPlanarMap from
    h (Nat.card G.edgeSet) G hP rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hP hcard
    by_cases hempty : G.edgeSet = ∅
    · have hGbot : G = ⊥ := by
        ext u v
        simp only [bot_adj, iff_false]
        intro huv
        have hmem : s(u, v) ∈ G.edgeSet := huv
        rw [hempty] at hmem
        exact hmem
      have he : G ≃g (⊥ : SimpleGraph V) := isoOfEq hGbot
      exact (he.isPlanarMap_mapRotationScheme).mp
        (isPlanarMap_bot (he.mapRotationScheme (geomCCWRotationScheme G pos hP)))
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      rcases e with ⟨u, v⟩
      let d₁ : G.Dart := ⟨(u, v), he⟩
      set H : SimpleGraph V := G.deleteEdges {d₁.edge}
      have hHlt : Nat.card H.edgeSet < n := by
        have hcardH : Nat.card H.edgeSet + 1 = Nat.card G.edgeSet := card_edgeSet_deleteEdgeDart d₁
        omega
      have hIH : (geomCCWRotationScheme H pos
          (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge}))).IsPlanarMap :=
        ih (Nat.card H.edgeSet) hHlt H (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge})) rfl
      rw [← geomCCWRotationScheme_deleteEdgeDart G pos hP d₁] at hIH
      by_cases hreach : H.Reachable d₁.fst d₁.snd
      · exact isPlanarMap_of_deleteEdgeDart_chord d₁ hIH hreach
          (not_sameCycle_facePerm_of_reachable_deleteEdge hP d₁ hreach)
      · exact isPlanarMap_of_deleteEdgeDart_bridge d₁ hIH hreach

end

end SimpleGraph
end Unit56

section Unit315
-- ryo.Planar
/-!
# TCS500 172 — from matched components to the official edit bound

This file formalizes the final deterministic comparison in
`paper/local-views-and-graph-edit/main.tex`. Two inputs remain explicit.
`CommonComponents` is the equal-local-views case of the manuscript's main
theorem. `PlaneSparse` is the planar edge bound for induced subgraphs.
Neither is asserted unconditionally here.
-/

open TCS500.Full.D
open scoped Classical

namespace ryo.Planar
noncomputable section

variable {n : ℕ}

/-- Count one copy of each pair, in the order used by `differentEdges`. -/
def pairs (P : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ P p.1 p.2

theorem mem_pairs (P : Fin n → Fin n → Prop) (p : Fin n × Fin n) :
    p ∈ pairs P ↔ p.1 < p.2 ∧ P p.1 p.2 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]

theorem diff_eq (G H : UG n) :
    differentEdges G H = (pairs fun i j => G i j ≠ H i j).card := by
  unfold differentEdges countTrue
  apply congrArg Finset.card
  apply Finset.ext
  intro p
  simp only [pairs, Finset.mem_filter]

private def ordered (e : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :=
  if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1)

/-- Sorting after relabeling cannot identify distinct increasing pairs. -/
private theorem ordered_inj (e : Equiv.Perm (Fin n))
    (P : Fin n → Fin n → Prop) :
    Set.InjOn (ordered e) (↑(pairs P) : Set (Fin n × Fin n)) := by
  rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
  have hij : i < j := ((mem_pairs P _).mp hp).1
  have hkl : k < l := ((mem_pairs P _).mp hq).1
  simp only [ordered] at he
  split at he <;> split at he <;>
    simp only [Prod.mk.injEq, e.injective.eq_iff] at he <;>
    rcases he with ⟨h₁, h₂⟩ <;> subst_vars
  all_goals first | rfl | exact (lt_asymm hij hkl).elim

theorem relabel_le (e : Equiv.Perm (Fin n)) (P : Fin n → Fin n → Prop)
    (symm : ∀ i j, P i j → P j i) :
    (pairs fun i j => P (e i) (e j)).card ≤ (pairs P).card := by
  refine Finset.card_le_card_of_injOn (ordered e) ?_ (ordered_inj e _)
  rintro ⟨i,j⟩ hp
  obtain ⟨hij, hP⟩ := (mem_pairs (fun i j => P (e i) (e j)) (i,j)).mp hp
  apply (mem_pairs P _).mpr
  change i < j at hij
  change P (e i) (e j) at hP
  by_cases h : e i < e j
  · simp only [ordered, if_pos h]
    exact ⟨h, hP⟩
  · simp only [ordered, if_neg h]
    exact ⟨lt_of_le_of_ne (le_of_not_gt h) (e.injective.ne hij.ne).symm, symm _ _ hP⟩

/-- The subgraph after deletions, with a selected union of components.
Closure is required only for edges remaining after the cuts. -/
structure Selection (G : UG n) where
  graph : UG n
  simple : AtlasA.simple graph
  sub : ∀ i j, graph i j = true → G i j = true
  kept : Finset (Fin n)
  closed : ∀ i j, graph i j = true → (i ∈ kept ↔ j ∈ kept)

/-- Sparsity measured directly in the original adjacency matrix. -/
def inside (G : UG n) (S : Finset (Fin n)) :=
  pairs fun i j => i ∈ S ∧ j ∈ S ∧ G i j = true

def PlaneSparse : Prop :=
  ∀ n (G : UG n), AtlasA.simple G → AtlasA.plane G →
    ∀ S : Finset (Fin n), (inside G S).card ≤ 3 * S.card

variable {G H : UG n}

def lost (A : Selection G) (i j : Fin n) : Prop :=
  G i j ≠ A.graph i j ∨ (i ∉ A.kept ∧ j ∉ A.kept ∧ G i j = true)

theorem lost_bound (A : Selection G) :
    (pairs (lost A)).card ≤ differentEdges G A.graph + (inside G A.keptᶜ).card := by
  rw [diff_eq]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  obtain ⟨hlt, hd | ⟨hi, hj, hg⟩⟩ := (mem_pairs (lost A) p).mp hp
  · exact Finset.mem_union_left _ ((mem_pairs _ _).mpr ⟨hlt, hd⟩)
  · apply Finset.mem_union_right
    exact (mem_pairs _ _).mpr ⟨hlt, Finset.mem_compl.mpr hi, Finset.mem_compl.mpr hj, hg⟩

theorem lost_symm (h : AtlasA.simple G) (A : Selection G) (i j : Fin n) :
    lost A i j → lost A j i := by
  unfold lost
  rw [h.2 i j, A.simple.2 i j]
  rintro (hd | ⟨hi, hj, hg⟩)
  · exact Or.inl hd
  · exact Or.inr ⟨hj, hi, hg⟩

theorem survives (A : Selection G) {i j : Fin n}
    (hg : G i j = true) (hl : ¬lost A i j) :
    i ∈ A.kept ∧ j ∈ A.kept ∧ A.graph i j = true := by
  have ha : A.graph i j = true :=
    (show G i j = A.graph i j from by
      by_contra hd
      exact hl (Or.inl hd)).symm.trans hg
  have hc := A.closed i j ha
  by_cases hi : i ∈ A.kept
  · exact ⟨hi, hc.mp hi, ha⟩
  · exact (hl (Or.inr ⟨hi, mt hc.mpr hi, hg⟩)).elim

/-- No global correspondence is included in the matching data. -/
structure Match (A : Selection G) (B : Selection H) where
  iso : {i // i ∈ A.kept} ≃ {j // j ∈ B.kept}
  adj : ∀ i j : {v // v ∈ A.kept}, A.graph i.val j.val = B.graph (iso i).val (iso j).val

variable {A : Selection G} {B : Selection H}

theorem Match.charge (m : Match A B) (i j : Fin n)
    (hd : G i j ≠ H (m.iso.extendSubtype i) (m.iso.extendSubtype j)) :
    lost A i j ∨ lost B (m.iso.extendSubtype i) (m.iso.extendSubtype j) := by
  by_contra hn
  have ha := fun h => hn (Or.inl h)
  have hb := fun h => hn (Or.inr h)
  by_cases hg : G i j = true
  · obtain ⟨hi, hj, he⟩ := survives A hg ha
    apply hd
    rw [hg, m.iso.extendSubtype_apply_of_mem i hi, m.iso.extendSubtype_apply_of_mem j hj]
    exact (B.sub _ _ ((m.adj ⟨i, hi⟩ ⟨j, hj⟩).symm.trans he)).symm
  · have hh : H (m.iso.extendSubtype i) (m.iso.extendSubtype j) = true := by
      cases h : H (m.iso.extendSubtype i) (m.iso.extendSubtype j) with
      | true => rfl
      | false => exact (hd ((Bool.eq_false_iff.mpr hg).trans h.symm)).elim
    obtain ⟨hi, hj, he⟩ := survives B hh hb
    have hi' : i ∈ A.kept := by
      by_contra h
      exact m.iso.extendSubtype_not_mem i h hi
    have hj' : j ∈ A.kept := by
      by_contra h
      exact m.iso.extendSubtype_not_mem j h hj
    rw [m.iso.extendSubtype_apply_of_mem i hi', m.iso.extendSubtype_apply_of_mem j hj'] at he
    exact hg (A.sub i j ((m.adj ⟨i, hi'⟩ ⟨j, hj'⟩).trans he))

/-- Exact deterministic bound before applying any planarity estimate. -/
theorem Match.edit (m : Match A B) (hH : AtlasA.simple H) :
    differentEdges G (fun i j => H (m.iso.extendSubtype i) (m.iso.extendSubtype j)) ≤
      (differentEdges G A.graph + (inside G A.keptᶜ).card) +
      (differentEdges H B.graph + (inside H B.keptᶜ).card) := by
  rw [diff_eq]
  let e := m.iso.extendSubtype
  let P := fun i j => lost B (e i) (e j)
  refine le_trans ?_ (Nat.add_le_add (lost_bound A)
    (le_trans (relabel_le e (lost B) (lost_symm hH B)) (lost_bound B)))
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le (pairs (lost A)) (pairs P))
  intro p hp
  obtain ⟨hlt, hd⟩ := (mem_pairs (fun i j => G i j ≠ H (e i) (e j)) p).mp hp
  rcases m.charge _ _ hd with h | h
  · exact Finset.mem_union_left _ ((mem_pairs (lost A) p).mpr ⟨hlt, h⟩)
  · exact Finset.mem_union_right _ ((mem_pairs P p).mpr ⟨hlt, h⟩)

/-- Remaining matching theorem at zero local discrepancy. Only the size
of the first selected set needs to be estimated. -/
def CommonComponents : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ r : ℕ, 1 ≤ r ∧ ∀ n : ℕ, 1 ≤ n → ∀ G H : UG n,
    AtlasA.simple G → AtlasA.simple H → AtlasA.plane G → AtlasA.plane H →
    (∃ e : Equiv.Perm (Fin n), ∀ i, nearRoot G H r i (e i)) →
    ∃ (A : Selection G) (B : Selection H), Nonempty (Match A B) ∧
      (differentEdges G A.graph : ℝ) + differentEdges H B.graph ≤ γ * n ∧
      (A.keptᶜ.card : ℝ) ≤ γ * n

theorem planarLocal_of_commonComponents
    (sparse : PlaneSparse) (common : CommonComponents) : planarLocal := by
  intro ε hε
  obtain ⟨r, hr, hc⟩ := common (ε / 7) (div_pos hε (by norm_num))
  refine ⟨r, hr, ?_⟩
  intro n hn G H hG hH pG pH hv
  obtain ⟨A, B, ⟨m⟩, hdel, hsize⟩ := hc n hn G H hG hH pG pH hv
  refine ⟨m.iso.extendSubtype, ?_⟩
  have heq : A.kept.card = B.kept.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr m.iso
  have heqc : B.keptᶜ.card = A.keptᶜ.card := by rw [Finset.card_compl, Finset.card_compl, heq]
  have bound := (m.edit hH).trans (Nat.add_le_add
    (Nat.add_le_add_left (sparse n G hG pG A.keptᶜ) _)
    (Nat.add_le_add_left (sparse n H hH pH B.keptᶜ) _))
  rw [heqc] at bound
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr bound)
  push_cast
  linarith only [hdel, hsize]

end
end ryo.Planar
end Unit315

section Unit316
-- ryo.InducedPlane
/-! Restriction of the official straight-line planarity predicate. -/

open scoped Classical

namespace ryo.InducedPlane

noncomputable section

private theorem mem_undirectedList_iff_u316 {n : ℕ} (g : AtlasA.Graph n)
    (i j : Fin n) : (i, j) ∈ AtlasA.undirectedList g ↔ i < j ∧ g i j = true := by
  simp [AtlasA.undirectedList, AtlasA.arcList, and_comm]

private def onSeg {n : ℕ} (p : Fin n → ℝ × ℝ)
    (u v : Fin n) (x : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    x.1 = (1 - t) * (p u).1 + t * (p v).1 ∧
    x.2 = (1 - t) * (p u).2 + t * (p v).2

/-- An order-preserving injection transports a straight-line plane drawing
to the induced graph on its vertex range. -/
theorem plane_reindex {n k : ℕ} (g : AtlasA.Graph n)
    (e : Fin k ↪o Fin n) (hg : AtlasA.plane g) :
    AtlasA.plane (fun i j => g (e i) (e j)) := by
  rcases hg with ⟨p, hp, hn, hc⟩
  change (∀ ed ∈ AtlasA.undirectedList g, ∀ v, ¬onSeg p ed.1 ed.2 (p v)) at hn
  change (∀ ed ∈ AtlasA.undirectedList g, ∀ f ∈ AtlasA.undirectedList g,
    ed ≠ f → ¬∃ x, onSeg p ed.1 ed.2 x ∧ onSeg p f.1 f.2 x) at hc
  refine ⟨p ∘ e, hp.comp e.injective, ?_, ?_⟩
  · intro ⟨i, j⟩ hed v
    have hij := (mem_undirectedList_iff_u316 _ i j).mp hed
    have hmem := (mem_undirectedList_iff_u316 g (e i) (e j)).mpr
      ⟨e.strictMono hij.1, hij.2⟩
    exact hn (e i, e j) hmem (e v)
  · intro ⟨i, j⟩ hed ⟨a, b⟩ hfd hne
    have hij := (mem_undirectedList_iff_u316 _ i j).mp hed
    have hab := (mem_undirectedList_iff_u316 _ a b).mp hfd
    have hi := (mem_undirectedList_iff_u316 g (e i) (e j)).mpr
      ⟨e.strictMono hij.1, hij.2⟩
    have ha := (mem_undirectedList_iff_u316 g (e a) (e b)).mpr
      ⟨e.strictMono hab.1, hab.2⟩
    have hne' : (e i, e j) ≠ (e a, e b) := by
      intro heq
      apply hne
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Prod.ext (e.injective h1) (e.injective h2)
    exact hc (e i, e j) hi (e a, e b) ha hne'

/-- The official drawing predicate survives restriction to any set of vertices. -/
theorem plane_induced {n : ℕ} (g : AtlasA.Graph n)
    (S : Finset (Fin n)) (hg : AtlasA.plane g) :
    AtlasA.plane (fun i j : Fin S.card =>
      g (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j)) :=
  plane_reindex g (S.orderEmbOfFin rfl) hg

private theorem simple_reindex {n k : ℕ} (g : AtlasA.Graph n)
    (e : Fin k → Fin n) (hg : AtlasA.simple g) :
    AtlasA.simple (fun i j => g (e i) (e j)) := by
  constructor
  · intro i
    exact hg.1 (e i)
  · intro i j
    exact hg.2 (e i) (e j)

private theorem inside_eq_image {n : ℕ} (g : AtlasA.Graph n)
    (S : Finset (Fin n)) :
    ryo.Planar.inside g S =
      (ryo.Planar.pairs fun i j : Fin S.card =>
        g (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j) = true).image
        (fun p => (S.orderEmbOfFin rfl p.1, S.orderEmbOfFin rfl p.2)) := by
  let e := S.orderEmbOfFin rfl
  let iso := S.orderIsoOfFin rfl
  ext ⟨u, v⟩
  simp only [ryo.Planar.mem_pairs, ryo.Planar.inside, Finset.mem_image]
  constructor
  · rintro ⟨huv, hu, hv, hg⟩
    let i : Fin S.card := iso.symm ⟨u, hu⟩
    let j : Fin S.card := iso.symm ⟨v, hv⟩
    have hi : e i = u := by
      change (iso (iso.symm ⟨u, hu⟩)).val = u
      simp
    have hj : e j = v := by
      change (iso (iso.symm ⟨v, hv⟩)).val = v
      simp
    refine ⟨(i,j), ?_, ?_⟩
    · constructor
      · exact e.strictMono.lt_iff_lt.mp (by simpa [hi, hj] using huv)
      · change g (e i) (e j) = true
        simpa only [hi, hj] using hg
    · exact Prod.ext hi hj
  · rintro ⟨⟨i,j⟩, ⟨hij, hg⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨e.strictMono hij, S.orderEmbOfFin_mem rfl i,
      S.orderEmbOfFin_mem rfl j, hg⟩

/-- One whole-graph planar edge bound implies the uniform bound for all
induced subgraphs, with no extra geometric hypothesis. -/
theorem planeSparse_of_whole
    (whole : ∀ (k : ℕ) (h : AtlasA.Graph k),
      AtlasA.simple h → AtlasA.plane h →
      (ryo.Planar.pairs fun i j => h i j = true).card ≤ 3 * k) :
    ryo.Planar.PlaneSparse := by
  intro n g hsimple hplane S
  rw [inside_eq_image]
  let e := S.orderEmbOfFin rfl
  have hinj : Function.Injective (fun p : Fin S.card × Fin S.card => (e p.1, e p.2)) := by
    rintro ⟨i,j⟩ ⟨a,b⟩ heq
    obtain ⟨h1,h2⟩ := Prod.mk.inj heq
    exact Prod.ext (e.injective h1) (e.injective h2)
  rw [Finset.card_image_of_injective _ hinj]
  exact whole S.card (fun i j => g (e i) (e j))
    (simple_reindex g e hsimple) (plane_reindex g e hplane)

end
end ryo.InducedPlane
end Unit316

section Unit317
-- ryo.Components
/-! Matching whole copies, with no vertex labels shared between inputs. -/

open TCS500.Full.D
open scoped Classical BigOperators

namespace ryo.Planar
noncomputable section

variable {n k : ℕ} {G H : UG n}
variable {D : Dictionary k}

theorem slots_card (D : Dictionary k) (m : Fin k → ℕ) :
    Fintype.card (Slots D m) = ∑ i, m i * D.size i := by
  simp only [Slots, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]

theorem Layout.total (L : Layout G D) : ∑ i, L.hist i = (n : ℝ) := by
  have h := Fintype.card_congr L.loc
  rw [Fintype.card_fin, slots_card] at h
  simpa only [hist, Nat.cast_sum] using congrArg (fun j : ℕ => (j : ℝ)) h.symm

/-- Select the first d(i) complete copies of each type i. -/
def Layout.take (L : Layout G D) (d : Fin k → ℕ) : Selection G where
  graph := L.graph
  simple := L.simple
  sub := L.sub
  kept := Finset.univ.filter fun v => (L.loc v).2.1.val < d (L.loc v).1
  closed := by
    intro i j h
    rw [L.rule, link] at h
    split at h
    · rename_i he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, he.2, he.1]
    · contradiction

theorem Layout.keep (L : Layout G D) (d : Fin k → ℕ) (v : Fin n) :
    v ∈ (L.take d).kept ↔ (L.loc v).2.1.val < d (L.loc v).1 := by
  simp only [take, Finset.mem_filter, Finset.mem_univ, true_and]

def widen {d m : Fin k → ℕ} (h : ∀ i, d i ≤ m i) (x : Slots D d) : Slots D m :=
  ⟨x.1, ⟨x.2.1.val, lt_of_lt_of_le x.2.1.isLt (h x.1)⟩, x.2.2⟩

def address {m : Fin k → ℕ} (x : Slots D m) :=
  (x.1, x.2.1.val, x.2.2.val)

theorem address_inj (D : Dictionary k) (m : Fin k → ℕ) :
    Function.Injective (address (D := D) (m := m)) := by
  rintro ⟨i, a, b⟩ ⟨j, c, e⟩ h
  simp only [address, Prod.mk.injEq] at h
  obtain ⟨rfl, h₁, h₂⟩ := h
  rw [Fin.ext h₁, Fin.ext h₂]

def Layout.enumerate (L : Layout G D) (d : Fin k → ℕ) (h : ∀ i, d i ≤ L.copies i) :
    {v // v ∈ (L.take d).kept} ≃ Slots D d where
  toFun v := ⟨(L.loc v.val).1, ⟨(L.loc v.val).2.1.val, (L.keep d _).mp v.property⟩,
    (L.loc v.val).2.2⟩
  invFun x := ⟨L.loc.symm (widen h x), by
    rw [L.keep, Equiv.apply_symm_apply]
    exact x.2.1.isLt⟩
  left_inv v := by
    apply Subtype.ext
    exact L.loc.symm_apply_apply v.val
  right_inv x := by
    apply address_inj D d
    change address (L.loc (L.loc.symm (widen h x))) = address x
    rw [Equiv.apply_symm_apply]
    rfl

theorem Layout.adjacency (L : Layout G D) (d : Fin k → ℕ) (h : ∀ i, d i ≤ L.copies i)
    (x y : {v // v ∈ (L.take d).kept}) :
    (L.take d).graph x.val y.val =
      link D (L.enumerate d h x) (L.enumerate d h y) :=
  L.rule _ _

def align (L : Layout G D) (M : Layout H D) (d : Fin k → ℕ)
    (h : ∀ i, d i ≤ L.copies i) (h' : ∀ i, d i ≤ M.copies i) :
    Match (L.take d) (M.take d) where
  iso := (L.enumerate d h).trans (M.enumerate d h').symm
  adj := by
    intro x y
    rw [L.adjacency d h, M.adjacency d h']
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Exact mismatch count in vertices, not in the number of parts. -/
theorem unmatched (L : Layout G D) (M : Layout H D) :
    2 * (((L.take (fun i => min (L.copies i) (M.copies i))).keptᶜ.card : ℕ) : ℝ) =
      ∑ i, |L.hist i - M.hist i| := by
  let d := fun i => min (L.copies i) (M.copies i)
  have hc := Fintype.card_congr (L.enumerate d (fun _ => min_le_left _ _))
  rw [Fintype.card_coe, slots_card] at hc
  have ht : ((L.take d).kept.card : ℝ) =
      ∑ i, ((d i * D.size i : ℕ) : ℝ) := by rw [hc, Nat.cast_sum]
  have hh : (∑ i, |L.hist i - M.hist i|) =
      ∑ i, (L.hist i + M.hist i - 2 * ((d i * D.size i : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (L.copies i) (M.copies i) with hi | hi
    · have hi' : L.hist i ≤ M.hist i := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hi)
      rw [abs_of_nonpos (sub_nonpos.mpr hi')]
      simp only [d, min_eq_left hi, Layout.hist]
      ring
    · have hi' : M.hist i ≤ L.hist i := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hi)
      rw [abs_of_nonneg (sub_nonneg.mpr hi')]
      simp only [d, min_eq_right hi, Layout.hist]
      ring
  rw [hh, Finset.sum_sub_distrib, Finset.sum_add_distrib, L.total, M.total,
    ← Finset.mul_sum, ← ht]
  change 2 * ((↑((L.take d).keptᶜ.card)) : ℝ) = _
  have he := Finset.card_add_card_compl (L.take d).kept
  rw [Fintype.card_fin] at he
  have he' := congrArg (fun j : ℕ => (j : ℝ)) he
  push_cast at he'
  linarith
theorem loss_bound (L : Layout G D) (M : Layout H D)
    (K J : Fin n → Fin k → ℝ) (e : Equiv.Perm (Fin n)) (h : ∀ v, K v = J (e v)) :
    ((differentEdges G L.graph : ℝ) + differentEdges H M.graph) +
      2 * ((↑((L.take (fun i => min (L.copies i) (M.copies i))).keptᶜ.card)) : ℝ) ≤
      loss L K + loss M J := by
  have eq : prediction K = prediction J := by
    funext i
    unfold prediction
    simp only [h]
    exact Equiv.sum_comp e (fun v => J v i)
  rw [unmatched]
  unfold loss
  rw [eq]
  have hdist : (∑ i, |L.hist i - M.hist i|) ≤
      (∑ i, |L.hist i - prediction J i|) + ∑ i, |M.hist i - prediction J i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_sub_comm (M.hist i) (prediction J i)]
    exact abs_sub_le _ _ _
  linarith only [hdist]

/-- A certificate from the common random partition rule. It suffices to
exhibit a single realization with small total loss for the pair. It does
not prescribe a correspondence of components. -/
def LocalFit : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ r : ℕ, 1 ≤ r ∧ ∀ n : ℕ, 1 ≤ n → ∀ G H : UG n,
    AtlasA.simple G → AtlasA.simple H → AtlasA.plane G → AtlasA.plane H →
    ∃ (k : ℕ) (D : Dictionary k) (L : Layout G D) (M : Layout H D)
      (K J : Fin n → Fin k → ℝ), (∀ i j, nearRoot G H r i j → K i = J j) ∧
      loss L K + loss M J ≤ γ * n

theorem commonComponents_of_localFit (fit : LocalFit) : CommonComponents := by
  intro γ hγ
  obtain ⟨r, hr, f⟩ := fit γ hγ
  refine ⟨r, hr, ?_⟩
  rintro n hn G H hg hh pg ph ⟨e, he⟩
  obtain ⟨k, D, L, M, K, J, hK, hb⟩ := f n hn G H hg hh pg ph
  let d := fun i => min (L.copies i) (M.copies i)
  refine ⟨L.take d, M.take d, ⟨align L M d (fun _ => min_le_left _ _)
    (fun _ => min_le_right _ _)⟩, ?_⟩
  have h := (loss_bound L M K J e (fun v => hK v _ (he v))).trans hb
  have h₁ := Nat.cast_nonneg (α := ℝ) (differentEdges G L.graph)
  have h₂ := Nat.cast_nonneg (α := ℝ) (differentEdges H M.graph)
  have h₃ := Nat.cast_nonneg (α := ℝ) (L.take d).keptᶜ.card
  change (differentEdges G L.graph : ℝ) + differentEdges H M.graph ≤ γ * n ∧ _
  constructor <;> linarith only [h, h₁, h₂, h₃]

theorem planarLocal_of_localFit (sparse : PlaneSparse) (fit : LocalFit) : planarLocal :=
  planarLocal_of_commonComponents sparse (commonComponents_of_localFit fit)

end
end ryo.Planar
end Unit317

section Unit318
-- ryo.Shared
/-! Transfer from a single randomized rule to every pair of planar graphs.
The rule can depend on the order n. The radius cannot. -/

open TCS500.Full.D
open scoped Classical BigOperators

namespace ryo.Planar
noncomputable section

theorem localFit_of_shared (h : SharedRule) : LocalFit := by
  intro γ hγ
  obtain ⟨r, hr, f⟩ := h (γ / 2) (div_pos hγ (by norm_num))
  refine ⟨r, hr, ?_⟩
  intro n hn G H hg hh pg ph
  obtain ⟨k, D, b, p, K, hp, hw, hl, hL⟩ := f n hn
  obtain ⟨L, hG⟩ := hL G hg pg
  obtain ⟨M, hH⟩ := hL H hh ph
  have hb : (Finset.univ : Finset (Fin b)).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty] at hw
    exact zero_ne_one hw
  have he : (∑ u, p u * (loss (L u) (K u G) + loss (M u) (K u H))) ≤
      ∑ u, p u * (γ * n) := by
    rw [← Finset.sum_mul, hw, one_mul]
    simp only [mul_add, Finset.sum_add_distrib]
    linarith only [hG, hH]
  obtain ⟨u, _, hu⟩ := Finset.exists_le_of_sum_le hb he
  exact ⟨k, D, L u, M u, K u G, K u H, (fun i j => hl u G H i j hg hh pg ph),
    le_of_mul_le_mul_left hu (hp u)⟩

theorem planarLocal_of_shared (sparse : PlaneSparse) (h : SharedRule) : planarLocal :=
  planarLocal_of_localFit sparse (localFit_of_shared h)

end
end ryo.Planar
end Unit318

section Unit319
-- ryo.PlaneSparse
namespace ryo.PlaneDrawingBridge

theorem planeSparse : ryo.Planar.PlaneSparse := by
  apply ryo.InducedPlane.planeSparse_of_whole
  intro k g hg hp
  obtain ⟨p, hd⟩ := straightLineDrawing_of_plane g hg hp
  have he := SimpleGraph.RotationScheme.edge_bound _
    (SimpleGraph.isPlanarMap_geomCCWRotationScheme (graph g) p hd)
  rw [edgeSet_ncard_eq_edges g hg, Fintype.card_fin] at he
  have heq : (ryo.Planar.pairs (fun i j => g i j = true)).card = AtlasA.edges g := by
    unfold AtlasA.edges ryo.Planar.pairs
    apply congrArg Finset.card
    ext e
    simp
  rwa [heq]

end ryo.PlaneDrawingBridge

namespace ryo.Planar

/-- The official #172 statement now follows from the uniform shared local
rule alone. The geometric Euler input is discharged in this module. -/
theorem planarLocal_of_shared_rule (h : SharedRule) :
    TCS500.Full.D.planarLocal :=
  planarLocal_of_shared ryo.PlaneDrawingBridge.planeSparse h

end ryo.Planar
end Unit319

theorem solution : ryo.Planar.SharedRule → TCS500.Full.D.planarLocal := ryo.Planar.planarLocal_of_shared_rule
-- Includes adapted PaperLib and PlaneEuler433 sources from google-deepmind/formal-papers, revision 6fbdced1be1cb1154052f19f5ca64052e32dc819. Local changes include Lean 4.33.1 ports and consolidation into one file.
-- 
--                                  Apache License
--                            Version 2.0, January 2004
--                         http://www.apache.org/licenses/
-- 
--    TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION
-- 
--    1. Definitions.
-- 
--       "License" shall mean the terms and conditions for use, reproduction,
--       and distribution as defined by Sections 1 through 9 of this document.
-- 
--       "Licensor" shall mean the copyright owner or entity authorized by
--       the copyright owner that is granting the License.
-- 
--       "Legal Entity" shall mean the union of the acting entity and all
--       other entities that control, are controlled by, or are under common
--       control with that entity. For the purposes of this definition,
--       "control" means (i) the power, direct or indirect, to cause the
--       direction or management of such entity, whether by contract or
--       otherwise, or (ii) ownership of fifty percent (50%) or more of the
--       outstanding shares, or (iii) beneficial ownership of such entity.
-- 
--       "You" (or "Your") shall mean an individual or Legal Entity
--       exercising permissions granted by this License.
-- 
--       "Source" form shall mean the preferred form for making modifications,
--       including but not limited to software source code, documentation
--       source, and configuration files.
-- 
--       "Object" form shall mean any form resulting from mechanical
--       transformation or translation of a Source form, including but
--       not limited to compiled object code, generated documentation,
--       and conversions to other media types.
-- 
--       "Work" shall mean the work of authorship, whether in Source or
--       Object form, made available under the License, as indicated by a
--       copyright notice that is included in or attached to the work
--       (an example is provided in the Appendix below).
-- 
--       "Derivative Works" shall mean any work, whether in Source or Object
--       form, that is based on (or derived from) the Work and for which the
--       editorial revisions, annotations, elaborations, or other modifications
--       represent, as a whole, an original work of authorship. For the purposes
--       of this License, Derivative Works shall not include works that remain
--       separable from, or merely link (or bind by name) to the interfaces of,
--       the Work and Derivative Works thereof.
-- 
--       "Contribution" shall mean any work of authorship, including
--       the original version of the Work and any modifications or additions
--       to that Work or Derivative Works thereof, that is intentionally
--       submitted to Licensor for inclusion in the Work by the copyright owner
--       or by an individual or Legal Entity authorized to submit on behalf of
--       the copyright owner. For the purposes of this definition, "submitted"
--       means any form of electronic, verbal, or written communication sent
--       to the Licensor or its representatives, including but not limited to
--       communication on electronic mailing lists, source code control systems,
--       and issue tracking systems that are managed by, or on behalf of, the
--       Licensor for the purpose of discussing and improving the Work, but
--       excluding communication that is conspicuously marked or otherwise
--       designated in writing by the copyright owner as "Not a Contribution."
-- 
--       "Contributor" shall mean Licensor and any individual or Legal Entity
--       on behalf of whom a Contribution has been received by Licensor and
--       subsequently incorporated within the Work.
-- 
--    2. Grant of Copyright License. Subject to the terms and conditions of
--       this License, each Contributor hereby grants to You a perpetual,
--       worldwide, non-exclusive, no-charge, royalty-free, irrevocable
--       copyright license to reproduce, prepare Derivative Works of,
--       publicly display, publicly perform, sublicense, and distribute the
--       Work and such Derivative Works in Source or Object form.
-- 
--    3. Grant of Patent License. Subject to the terms and conditions of
--       this License, each Contributor hereby grants to You a perpetual,
--       worldwide, non-exclusive, no-charge, royalty-free, irrevocable
--       (except as stated in this section) patent license to make, have made,
--       use, offer to sell, sell, import, and otherwise transfer the Work,
--       where such license applies only to those patent claims licensable
--       by such Contributor that are necessarily infringed by their
--       Contribution(s) alone or by combination of their Contribution(s)
--       with the Work to which such Contribution(s) was submitted. If You
--       institute patent litigation against any entity (including a
--       cross-claim or counterclaim in a lawsuit) alleging that the Work
--       or a Contribution incorporated within the Work constitutes direct
--       or contributory patent infringement, then any patent licenses
--       granted to You under this License for that Work shall terminate
--       as of the date such litigation is filed.
-- 
--    4. Redistribution. You may reproduce and distribute copies of the
--       Work or Derivative Works thereof in any medium, with or without
--       modifications, and in Source or Object form, provided that You
--       meet the following conditions:
-- 
--       (a) You must give any other recipients of the Work or
--           Derivative Works a copy of this License; and
-- 
--       (b) You must cause any modified files to carry prominent notices
--           stating that You changed the files; and
-- 
--       (c) You must retain, in the Source form of any Derivative Works
--           that You distribute, all copyright, patent, trademark, and
--           attribution notices from the Source form of the Work,
--           excluding those notices that do not pertain to any part of
--           the Derivative Works; and
-- 
--       (d) If the Work includes a "NOTICE" text file as part of its
--           distribution, then any Derivative Works that You distribute must
--           include a readable copy of the attribution notices contained
--           within such NOTICE file, excluding those notices that do not
--           pertain to any part of the Derivative Works, in at least one
--           of the following places: within a NOTICE text file distributed
--           as part of the Derivative Works; within the Source form or
--           documentation, if provided along with the Derivative Works; or,
--           within a display generated by the Derivative Works, if and
--           wherever such third-party notices normally appear. The contents
--           of the NOTICE file are for informational purposes only and
--           do not modify the License. You may add Your own attribution
--           notices within Derivative Works that You distribute, alongside
--           or as an addendum to the NOTICE text from the Work, provided
--           that such additional attribution notices cannot be construed
--           as modifying the License.
-- 
--       You may add Your own copyright statement to Your modifications and
--       may provide additional or different license terms and conditions
--       for use, reproduction, or distribution of Your modifications, or
--       for any such Derivative Works as a whole, provided Your use,
--       reproduction, and distribution of the Work otherwise complies with
--       the conditions stated in this License.
-- 
--    5. Submission of Contributions. Unless You explicitly state otherwise,
--       any Contribution intentionally submitted for inclusion in the Work
--       by You to the Licensor shall be under the terms and conditions of
--       this License, without any additional terms or conditions.
--       Notwithstanding the above, nothing herein shall supersede or modify
--       the terms of any separate license agreement you may have executed
--       with Licensor regarding such Contributions.
-- 
--    6. Trademarks. This License does not grant permission to use the trade
--       names, trademarks, service marks, or product names of the Licensor,
--       except as required for reasonable and customary use in describing the
--       origin of the Work and reproducing the content of the NOTICE file.
-- 
--    7. Disclaimer of Warranty. Unless required by applicable law or
--       agreed to in writing, Licensor provides the Work (and each
--       Contributor provides its Contributions) on an "AS IS" BASIS,
--       WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
--       implied, including, without limitation, any warranties or conditions
--       of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
--       PARTICULAR PURPOSE. You are solely responsible for determining the
--       appropriateness of using or redistributing the Work and assume any
--       risks associated with Your exercise of permissions under this License.
-- 
--    8. Limitation of Liability. In no event and under no legal theory,
--       whether in tort (including negligence), contract, or otherwise,
--       unless required by applicable law (such as deliberate and grossly
--       negligent acts) or agreed to in writing, shall any Contributor be
--       liable to You for damages, including any direct, indirect, special,
--       incidental, or consequential damages of any character arising as a
--       result of this License or out of the use or inability to use the
--       Work (including but not limited to damages for loss of goodwill,
--       work stoppage, computer failure or malfunction, or any and all
--       other commercial damages or losses), even if such Contributor
--       has been advised of the possibility of such damages.
-- 
--    9. Accepting Warranty or Additional Liability. While redistributing
--       the Work or Derivative Works thereof, You may choose to offer,
--       and charge a fee for, acceptance of support, warranty, indemnity,
--       or other liability obligations and/or rights consistent with this
--       License. However, in accepting such obligations, You may act only
--       on Your own behalf and on Your sole responsibility, not on behalf
--       of any other Contributor, and only if You agree to indemnify,
--       defend, and hold each Contributor harmless for any liability
--       incurred by, or claims asserted against, such Contributor by reason
--       of your accepting any such warranty or additional liability.
-- 
--    END OF TERMS AND CONDITIONS
-- 
--    APPENDIX: How to apply the Apache License to your work.
-- 
--       To apply the Apache License to your work, attach the following
--       boilerplate notice, with the fields enclosed by brackets "[]"
--       replaced with your own identifying information. (Don't include
--       the brackets!)  The text should be enclosed in the appropriate
--       comment syntax for the file format. We also recommend that a
--       file or class name and description of purpose be included on the
--       same "printed page" as the copyright notice for easier
--       identification within third-party archives.
-- 
--    Copyright [yyyy] [name of copyright owner]
-- 
--    Licensed under the Apache License, Version 2.0 (the "License");
--    you may not use this file except in compliance with the License.
--    You may obtain a copy of the License at
-- 
--        http://www.apache.org/licenses/LICENSE-2.0
-- 
--    Unless required by applicable law or agreed to in writing, software
--    distributed under the License is distributed on an "AS IS" BASIS,
--    WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--    See the License for the specific language governing permissions and
--    limitations under the License.
