import FlowTrim
import FlowLift
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid

/-!
Attainment of extension costs and support maxima. We use coordinatewise
compactness in the space of ambient pseudometrics. The last section applies
the resulting optimizer to the directed edge representation of FlowLift.
-/

noncomputable section
namespace FlowTrim
variable {A V E X : Type}

private theorem closed_all {Y I : Type} [TopologicalSpace Y] (P : Y → I → Prop)
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma closed_pseudo (X : Type) : IsClosed {d : DistFn X | IsPseudo d} := by
  let s₁ := {d : DistFn X | ∀ x, d x x = 0}
  let s₂ := {d : DistFn X | ∀ x y, 0 ≤ d x y}
  let s₃ := {d : DistFn X | ∀ x y, d x y = d y x}
  let s₄ := {d : DistFn X | ∀ x y z, d x z ≤ d x y + d y z}
  have h₁ : IsClosed s₁ := by
    apply closed_all
    intro x
    exact isClosed_eq (continuous_apply_apply x x) continuous_const
  have h₂ : IsClosed s₂ := by
    apply closed_all
    intro x
    apply closed_all
    intro y
    exact isClosed_le continuous_const (continuous_apply_apply x y)
  have h₃ : IsClosed s₃ := by
    apply closed_all
    intro x
    apply closed_all
    intro y
    exact isClosed_eq (continuous_apply_apply x y) (continuous_apply_apply y x)
  have h₄ : IsClosed s₄ := by
    apply closed_all
    intro x
    apply closed_all
    intro y
    apply closed_all
    intro z
    exact isClosed_le (continuous_apply_apply x z)
      ((continuous_apply_apply x y).add (continuous_apply_apply y z))
  have he : {d : DistFn X | IsPseudo d} = s₁ ∩ (s₂ ∩ (s₃ ∩ s₄)) := by
    ext d
    exact ⟨fun h => ⟨h.refl,h.nonneg,h.symm,h.triangle⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  rw [he]
  exact h₁.inter (h₂.inter (h₃.inter h₄))

namespace Network

variable (G : Network A V E)

/-- The terminal restriction of an ambient distance. -/
def restrict (d : DistFn V) : DistFn A := fun i j => d (G.terminal i) (G.terminal j)

theorem restrict_cont : Continuous G.restrict := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_apply_apply (G.terminal i) (G.terminal j)

theorem restrict_extends {d : DistFn V} (hd : IsPseudo d) : G.Extends (G.restrict d) d :=
  ⟨hd, fun _ _ => rfl⟩

variable [Fintype E]

theorem cost_cont : Continuous G.cost := by
  unfold cost
  apply continuous_finsetSum
  intro e _
  exact continuous_const.mul (continuous_apply_apply (G.left e) (G.right e))

def budget (B : ℝ) : Set (DistFn V) := {d | IsPseudo d ∧ G.cost d ≤ B}

theorem budget_compact (hc : ∀ x y, G.Linked x y) (B : ℝ) :
    IsCompact (G.budget B) := by
  choose C hC hbound using fun x y => G.bound_along_path (hc x y)
  let box : Set (DistFn V) := {d | ∀ x y, d x y ∈ Set.Icc 0 (C x y * B)}
  have hb : IsCompact box := by
    exact isCompact_pi_infinite (s := fun x : V =>
      {r : V → ℝ | ∀ y, r y ∈ Set.Icc 0 (C x y * B)}) fun x =>
        isCompact_pi_infinite (s := fun y : V => Set.Icc (0 : ℝ) (C x y * B))
          (fun _ => isCompact_Icc)
  have hs : IsClosed (G.budget B) :=
    (closed_pseudo V).inter (isClosed_le G.cost_cont continuous_const)
  apply hb.of_isClosed_subset hs
  intro d hd x y
  exact ⟨hd.1.nonneg x y, (hbound x y d hd.1).trans
    (mul_le_mul_of_nonneg_left hd.2 (hC x y).le)⟩

theorem exists_minimizer (hc : ∀ x y, G.Linked x y) (a : A)
    {q : DistFn A} (hq : IsPseudo q) :
    ∃ d, G.Extends q d ∧ G.cost d = G.phi q := by
  obtain ⟨t,d,hd,he⟩ := G.costs_nonempty a hq
  have hr : IsClosed {r | G.restrict r = q} :=
    isClosed_eq G.restrict_cont continuous_const
  have hset := (G.budget_compact hc t).inter_right hr
  have hne : (G.budget t ∩ {r | G.restrict r = q}).Nonempty :=
    ⟨d, ⟨hd.1, he.le⟩, funext fun i => funext (hd.2 i)⟩
  obtain ⟨r,hr',hmin⟩ := hset.exists_isMinOn hne G.cost_cont.continuousOn
  have hrq : G.restrict r = q := hr'.2
  have hreq : G.Extends q r := hrq ▸ G.restrict_extends hr'.1.1
  refine ⟨r,hreq,(G.phi_eq_of_minimum a hq hreq ?_).symm⟩
  intro s hs
  rcases le_total (G.cost s) t with hst | hts
  · exact hmin ⟨⟨hs.1,hst⟩, funext fun i => funext (hs.2 i)⟩
  · exact le_trans hr'.1.2 hts

/-- This is the projection of the ambient budget set. -/
def terminalBall : Set (DistFn A) := {q | IsPseudo q ∧ G.phi q ≤ 1}

theorem ball_eq_image (hc : ∀ x y, G.Linked x y) (a : A) :
    G.terminalBall = G.restrict '' G.budget 1 := by
  ext q
  constructor
  · intro hq
    obtain ⟨d,hd,he⟩ := G.exists_minimizer hc a hq.1
    exact ⟨d,⟨hd.1,he.le.trans hq.2⟩,funext fun i => funext (hd.2 i)⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨hd.1.pull G.terminal,(G.phi_le_cost (G.restrict_extends hd.1)).trans hd.2⟩

theorem terminalBall_compact (hc : ∀ x y, G.Linked x y) (a : A) :
    IsCompact G.terminalBall := by
  rw [G.ball_eq_image hc a]
  exact (G.budget_compact hc 1).image G.restrict_cont

theorem terminalBall_nonempty : G.terminalBall.Nonempty := by
  let d : DistFn V := fun _ _ => 0
  have hd : IsPseudo d := ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ _ => rfl,
    fun _ _ _ => by simp [d]⟩
  refine ⟨G.restrict d,hd.pull G.terminal, (G.phi_le_cost (G.restrict_extends hd)).trans ?_⟩
  simp [cost, d]

variable [Fintype A]

theorem exists_maximizer (hc : ∀ x y, G.Linked x y) (a : A) (y : DistFn A) :
    ∃ q, IsPseudo q ∧ G.phi q ≤ 1 ∧
      ∀ r, IsPseudo r → G.phi r ≤ 1 → pairing y r ≤ pairing y q := by
  have hp : Continuous (pairing y) := by
    unfold pairing
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (continuous_apply_apply i j)
  obtain ⟨q,hq,hmax⟩ := (G.terminalBall_compact hc a).exists_isMaxOn
    G.terminalBall_nonempty hp.continuousOn
  exact ⟨q,hq.1,hq.2,fun _ hr hu => hmax ⟨hr,hu⟩⟩

end Network
end FlowTrim

namespace FlowLift
open FlowTrim
variable {A V E : Type}

theorem PM.isPseudo (r : PM V) : IsPseudo r.d :=
  ⟨r.diag, r.nn, r.symm, r.tri⟩

def mkPM {d : DistFn V} (hd : IsPseudo d) : PM V :=
  ⟨d, hd.nonneg, hd.refl, hd.symm, hd.triangle⟩

namespace Graph
variable (G : Graph A V E) (hi : Function.Injective G.label)

def network : Network A V E :=
  ⟨G.label, hi, G.src, G.dst, G.cap, G.nn⟩

variable [Fintype E]

theorem cost_eq (r : PM V) : (G.network hi).cost r.d = cost G r := rfl

theorem extend_minimum (hc : ∀ x y, (G.network hi).Linked x y) (a : A)
    {q : DistFn A} (hq : IsPseudo q) :
    ∃ r : PM V, (∀ i j, r.d (G.label i) (G.label j) = q i j) ∧
      cost G r = (G.network hi).phi q := by
  obtain ⟨d,hd,he⟩ := (G.network hi).exists_minimizer hc a hq
  exact ⟨mkPM hd.1,hd.2,he⟩

variable [Fintype A]

omit [Fintype E] in
theorem bill_eq (y : DistFn A) (r : PM V) :
    pairing y ((G.network hi).restrict r.d) = bill G y r := rfl

theorem passes_iff (a : A) (y : DistFn A) :
    passes G y ↔ ∀ q, IsPseudo q → pairing y q ≤ (G.network hi).phi q := by
  constructor
  · intro h q hq
    apply (G.network hi).le_phi a hq
    intro d hd
    have he : (G.network hi).restrict d = q := funext fun i => funext (hd.2 i)
    rw [← he]
    exact h (mkPM hd.1)
  · intro h d
    exact (h _ (d.isPseudo.pull G.label)).trans
      ((G.network hi).phi_le_cost ((G.network hi).restrict_extends d.isPseudo))

/-- A violated demand supplies a budget-one maximizer, already realized
by an ambient pseudometric. This version does not require three terminals. -/
theorem exists_violating_maximizer (hc : ∀ x y, (G.network hi).Linked x y)
    (a : A) (y : DistFn A) (M : ℝ) (hM : 0 < M)
    (hfail : ¬ passes G (fun i j => M⁻¹ * y i j)) :
    ∃ q : DistFn A, IsPseudo q ∧ (G.network hi).phi q = 1 ∧
      M < pairing y q ∧
      (∀ r, IsPseudo r → (G.network hi).phi r ≤ 1 → pairing y r ≤ pairing y q) ∧
      ∃ d : PM V, (∀ i j, d.d (G.label i) (G.label j) = q i j) ∧ cost G d = 1 := by
  obtain ⟨q,hq,hu,hmax⟩ := (G.network hi).exists_maximizer hc a y
  have hv : M < pairing y q := by
    by_contra! h
    apply hfail
    intro r
    rw [bill_scale, inv_mul_le_iff₀ hM, ← G.bill_eq hi]
    exact ((G.network hi).dual_bound hM a y
      (fun d hd h₀ => le_trans (hmax d hd h₀) h) (r.isPseudo.pull G.label)).trans
      (mul_le_mul_of_nonneg_left
        ((G.network hi).phi_le_cost ((G.network hi).restrict_extends r.isPseudo)) hM.le)
  have he := (G.network hi).maximizer_cost_one a y hq hu hmax (hM.trans hv)
  obtain ⟨d,hd,hd'⟩ := G.extend_minimum hi hc a hq
  exact ⟨q,hq,he,hv,hmax,d,hd,hd'.trans he⟩

/-- After initialization, every selected test has a unit-cost ambient
realization and a tight triangle at every terminal. -/
theorem exists_greedy_test (hc : ∀ x y, (G.network hi).Linked x y)
    (hk : 3 ≤ Fintype.card A) (y : DistFn A) {η : ℝ} (hη : 0 < η)
    (hfail : ¬ passes G (fun i j => (1 + η)⁻¹ * y i j))
    (hpass : ∀ a, pairing y (fun i j => ((G.network hi).phi (cut a))⁻¹ * cut a i j) ≤ 1) :
    ∃ q : DistFn A, IsPseudo q ∧ (G.network hi).phi q = 1 ∧
      1 + η < pairing y q ∧
      (∀ r, IsPseudo r → (G.network hi).phi r ≤ 1 → pairing y r ≤ pairing y q) ∧
      Trimmed hk q ∧
      ∃ d : PM V, (∀ i j, d.d (G.label i) (G.label j) = q i j) ∧ cost G d = 1 := by
  obtain ⟨a⟩ := (Fintype.card_pos_iff.mp (show 0 < Fintype.card A by omega))
  obtain ⟨q,hq,hu,hv,hmax,hd⟩ :=
    G.exists_violating_maximizer hi hc a y (1 + η) (by linarith) hfail
  exact ⟨q,hq,hu,hv,hmax,(G.network hi).greedy_trimmed hk
    (fun i j => hc (G.label i) (G.label j)) y hq hu.le hmax (by linarith) hpass,hd⟩

end Graph
end FlowLift

end

#print axioms FlowTrim.Network.budget_compact
#print axioms FlowTrim.Network.exists_minimizer
#print axioms FlowTrim.Network.terminalBall_compact
#print axioms FlowTrim.Network.exists_maximizer
#print axioms FlowLift.Graph.passes_iff
#print axioms FlowLift.Graph.exists_violating_maximizer
#print axioms FlowLift.Graph.exists_greedy_test
