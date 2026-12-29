import Recover.Game
import Recover.LowerProbeTree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma

/-! # From randomized plans to a common finite tape

A plan may toss coins after receiving exact real answers. On any fixed finite
set of inputs, only finitely many answers occur at each query. Draw independent
tapes for all these answers in advance and follow the observed branch. This
preserves the expected cost bound on each individual input.
-/
namespace Recover
open Finset
open scoped Classical
noncomputable section

/-- A finite probability distribution on deterministic adaptive trees. -/
structure ProbeMixture (X : Type) where
  Ω : Type
  [tapes : Fintype Ω]
  w : Ω → ℝ
  nonneg : ∀ t, 0 ≤ w t
  total : ∑ t, w t = 1
  tree : Ω → ProbeTree X

attribute [instance] ProbeMixture.tapes

namespace ProbeMixture
variable {X J : Type}

def mean (m : ProbeMixture X) (d : Table X) : ℝ :=
  ∑ t, m.w t * ((m.tree t).queries d : ℝ)

def Valid (m : ProbeMixture X) (goal : Table X → Table X → Prop)
    (F : Finset (Table X)) (S : Domain X) (b : Bill X) : Prop :=
  ∀ d ∈ F, d ∈ S → (∀ t, goal ((m.tree t).output d) d) ∧ m.mean d ≤ b d

def fixed (d : Table X) : ProbeMixture X where
  Ω := Unit
  w := fun _ => 1
  nonneg := fun _ => zero_le_one
  total := by simp
  tree := fun _ => .leaf d

def mix [Fintype J] (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (m : J → ProbeMixture X) : ProbeMixture X where
  Ω := (i : J) × (m i).Ω
  w := fun t => w t.1 * (m t.1).w t.2
  nonneg := fun t => mul_nonneg (hw _) ((m _).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum, total, mul_one, hs]
  tree := fun t => (m t.1).tree t.2

theorem mean_mix [Fintype J] (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (m : J → ProbeMixture X) (d : Table X) :
    (mix w hw hs m).mean d = ∑ i, w i * (m i).mean d := by
  unfold mean
  simp only [mix, mul_sum, mul_assoc]
  exact Fintype.sum_sigma fun t : (i : J) × (m i).Ω =>
    w t.1 * ((m t.1).w t.2 * ((m t.1).tree t.2).queries d)

/-- Averaging an observable of just one tape over the full product. -/
theorem marginal [Fintype J] [DecidableEq J] (m : J → ProbeMixture X)
    (j : J) (g : (m j).Ω → ℝ) :
    (∑ t : (i : J) → (m i).Ω, (∏ i, (m i).w (t i)) * g (t j)) =
    ∑ a, (m j).w a * g a := by
  let G : (i : J) → (m i).Ω → ℝ := Function.update (fun _ _ => 1) j g
  have here : G j = g := Function.update_self _ _ _
  have there (i : J) (h : i ≠ j) : G i = fun _ => 1 :=
    Function.update_of_ne h _ _
  have prod (t : (i : J) → (m i).Ω) :
      (∏ i, (m i).w (t i)) * g (t j) = ∏ i, (m i).w (t i) * G i (t i) := by
    rw [prod_mul_distrib, Fintype.prod_eq_single (f := fun i => G i (t i)) j]
    · rw [here]
    · intro i h
      rw [there i h]
  simp_rw [prod]
  rw [← Fintype.prod_sum (fun i a => (m i).w a * G i a), Fintype.prod_eq_single j]
  · rw [here]
  · intro i h
    simp [there i h, total]

def branch (x y : X) (R : Finset ℝ) (m : R → ProbeMixture X) :
    ProbeMixture X where
  Ω := (i : R) → (m i).Ω
  w := fun t => ∏ i, (m i).w (t i)
  nonneg := fun t => prod_nonneg fun i _ => (m i).nonneg (t i)
  total := by
    rw [← Fintype.prod_sum (fun i => (m i).w)]
    simp [total]
  tree := fun t => .ask (x,y) fun v =>
    if h : v ∈ R then (m ⟨v,h⟩).tree (t ⟨v,h⟩) else .leaf 0

theorem mean_branch (x y : X) (R : Finset ℝ) (m : R → ProbeMixture X)
    (d : Table X) (hd : d x y ∈ R) :
    (branch x y R m).mean d = (m ⟨d x y,hd⟩).mean d + 1 := by
  have hsum := (branch x y R m).total
  simp only [mean, branch, ProbeTree.queries, hd, dite_true, Nat.cast_add, Nat.cast_one,
    mul_add, mul_one, sum_add_distrib] at hsum ⊢
  rw [hsum]
  exact congrArg (· + 1) (marginal m ⟨d x y,hd⟩
    fun a => ((m ⟨d x y,hd⟩).tree a).queries d)

variable {G : Table X → Table X → Prop} {S : Domain X} {F : Finset (Table X)}
  {b : Bill X}

private theorem valid_mix [Fintype J] (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (a : J → Bill X)
    (avg : ∀ d ∈ S, ∑ i, w i * a i d ≤ b d)
    (children : ∀ i, ∃ m : ProbeMixture X, m.Valid G F S (a i)) :
    ∃ m : ProbeMixture X, m.Valid G F S b := by
  let m := fun i => (children i).choose
  refine ⟨mix w hw hs m, ?_⟩
  intro d hd hs'
  constructor
  · intro t
    exact ((children t.1).choose_spec d hd hs').1 t.2
  · rw [mean_mix]
    exact (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((children i).choose_spec d hd hs').2 (hw i)).trans (avg d hs')

private theorem valid_ask (x y : X)
    (children : ∀ d ∈ S, ∃ m : ProbeMixture X,
      m.Valid G F (ask S x y d) (fun e => b e - 1)) :
    ∃ m : ProbeMixture X, m.Valid G F S b := by
  let R := (F.filter (· ∈ S)).image (fun d => d x y)
  have child (u : R) : ∃ m : ProbeMixture X,
      m.Valid G F {e ∈ S | e x y = (u : ℝ)} (fun e => b e - 1) := by
    obtain ⟨d, hd, hu⟩ := mem_image.mp u.2
    rw [← hu]
    exact children d (mem_filter.mp hd).2
  let m := fun u => (child u).choose
  refine ⟨branch x y R m, ?_⟩
  intro d hd hdS
  have h : d x y ∈ R := mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, hdS⟩, rfl⟩
  have e := (child ⟨d x y,h⟩).choose_spec d hd ⟨hdS, rfl⟩
  constructor
  · intro t
    simp only [branch, ProbeTree.output, h, dite_true]
    exact e.1 (t ⟨d x y,h⟩)
  · rw [mean_branch x y R m d h]
    exact (le_sub_iff_add_le.mp e.2)

end ProbeMixture

variable {X : Type} {P : Goal X} {S : Domain X} {b : Bill X}

/-- On a finite family of tables every plan has a finite-tape implementation
attaining its per-input bounds. The conclusion applies to any leaf guarantee
that can be realized by one output for the whole remaining domain. -/
theorem Plan.to_probe_mixture (plan : Plan P S b)
    (G : Table X → Table X → Prop) (finish : ∀ U, P U → ∃ a, ∀ d ∈ U, G a d)
    (F : Finset (Table X)) :
    ∃ m : ProbeMixture X, m.Valid G F S b := by
  induction plan with
  | empty h =>
    exact ⟨ProbeMixture.fixed 0, fun d _ hd => (h ⟨d,hd⟩).elim⟩
  | done h cost =>
    obtain ⟨a, ha⟩ := finish _ h
    refine ⟨ProbeMixture.fixed a, ?_⟩
    intro d _ hd
    refine ⟨fun _ => ha d hd, ?_⟩
    simpa [ProbeMixture.mean, ProbeMixture.fixed, ProbeTree.queries] using cost d hd
  | query x y _ ih =>
    exact ProbeMixture.valid_ask x y ih
  | @coin S b p pos le a c _ _ avg l r =>
    let w (i : Bool) := if i then p else 1-p
    have hw (i) : 0 ≤ w i := by cases i <;> simp [w, pos, le]
    have hs : ∑ i, w i = 1 := by rw [Fintype.sum_bool]; simp [w]
    refine ProbeMixture.valid_mix w hw hs (fun i => if i then a else c) ?_ ?_
    · intro d hd
      rw [Fintype.sum_bool]
      exact avg d hd
    · intro i
      cases i
      · exact r
      · exact l
  | @uniform S b I s ne a _ avg ih =>
    let w := fun _ : s => (s.card : ℝ)⁻¹
    have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ne)
    have hw (i) : 0 ≤ w i := inv_nonneg.mpr hpos.le
    have hs : ∑ i, w i = 1 := by
      simp only [w, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ hpos.ne'
    refine ProbeMixture.valid_mix w hw hs (fun i => a i) ?_ fun i => ih i i.2
    intro d hd
    change (∑ i : s, (s.card : ℝ)⁻¹ * a i d) ≤ b d
    rw [← mul_sum, inv_mul_le_iff₀ hpos, ← sum_subtype s (fun _ => Iff.rfl) (fun i => a i d)]
    exact avg d hd
  | mono _ le ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m, fun d hd hdS => ⟨(hm d hd hdS).1, (hm d hd hdS).2.trans (le d hdS)⟩⟩

/-- The finite-tape lower bound also applies to plans with arbitrary intermediate
random choices and a terminal goal guaranteeing accurate reconstruction. -/
theorem Plan.probe_lower {C I : Type*} [Fintype C] [Fintype I] [Nonempty I]
    (plan : Plan P S b)
    (finish : ∀ U, P U → ∃ a, ∀ d ∈ U, Accurate (1/2) a d)
    (D : (C → I) → Table X) (incl : ∀ z, D z ∈ S)
    (hgap : UnitGap D) (ht : OneTest D) :
    ∃ z, (Fintype.card C : ℝ) * (Fintype.card I - 1 : ℝ) / 6 ≤ b (D z) := by
  obtain ⟨m, hm⟩ := plan.to_probe_mixture _ finish (univ.image D)
  have hv (z) := hm (D z) (mem_image_of_mem D (mem_univ z)) (incl z)
  have ha : Reliable m.w (1/2) (fun t z => (m.tree t).output (D z)) D := by
    intro z
    have hs : tapeMass m.w (fun t => Accurate (1/2) ((m.tree t).output (D z)) (D z)) = 1 := by
      simp only [tapeMass, (hv z).1, ite_true, mul_one, m.total]
    rw [hs]
    norm_num
  obtain ⟨z, hz⟩ := ProbeTree.lower D hgap ht m.w m.nonneg m.total m.tree ha
  exact ⟨z, hz.trans (hv z).2⟩

end
end Recover
