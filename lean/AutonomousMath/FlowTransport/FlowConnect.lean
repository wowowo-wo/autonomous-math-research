import FlowOpt
import Mathlib.Data.Fintype.Sum

/-!
# A connected auxiliary graph

Choose a representative of each positive-capacity component. Add edges
from the representatives to a common representative. They cost zero in
the pseudometric obtained by gluing the components at these chosen
points. A demand supported within components therefore passes the same
metric tests in the two graphs.
-/

noncomputable section
namespace FlowLift
open FlowTrim Finset

variable {A V E : Type}

namespace PM

open Classical in
def part (r : V → V) (i x : V) : V := if r x = i then x else i

variable [Fintype V]

/-- The sum of the metrics projected to individual components. -/
def glue (d : PM V) (r : V → V) : PM V where
  d x y := ∑ i, d.d (part r i x) (part r i y)
  nn _ _ := sum_nonneg (fun _ _ => d.nn _ _)
  diag _ := by simp [d.diag]
  symm _ _ := sum_congr rfl fun _ _ => d.symm _ _
  tri x y z := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun _ _ => d.tri _ _ _)

theorem glue_same (d : PM V) (r : V → V) {x y : V} (h : r x = r y) :
    (d.glue r).d x y = d.d x y := by
  classical
  change ∑ i, d.d (part r i x) (part r i y) = _
  rw [sum_eq_single (r y)]
  · simp [part, h]
  · intro i _ hi
    simp [part, h, Ne.symm hi, d.diag]
  · simp

theorem glue_zero (d : PM V) (r : V → V) (hr : ∀ x, r (r x) = r x) (x y : V) :
    (d.glue r).d (r x) (r y) = 0 := by
  have he (i x : V) : part r i (r x) = i := by
    unfold part
    rw [hr]
    split
    · assumption
    · rfl
  simp [glue, he, d.diag]

end PM

namespace Graph

variable (G : Graph A V E) (hi : Function.Injective G.label)

theorem exists_representatives [Nonempty V] :
    ∃ r : V → V, (∀ x, (G.network hi).Linked x (r x)) ∧
      (∀ x y, (G.network hi).Linked x y → r x = r y) := by
  let r := fun x => Classical.epsilon ((G.network hi).Linked x)
  refine ⟨r,fun x => Classical.epsilon_spec (show ∃ y, (G.network hi).Linked x y from
    ⟨x,.refl x⟩),?_⟩
  intro x y h
  have he : (G.network hi).Linked x = (G.network hi).Linked y := by
    funext z
    exact propext ⟨fun hx => h.symm.trans hx,fun hy => h.trans hy⟩
  exact congrArg Classical.epsilon he

/-- Components containing terminals get distinct terminal labels.
All remaining components can share the code `none`. -/
theorem exists_code (r : V → V) :
    ∃ f : V → Option A, ∀ a b, f (r (G.label a)) = f (r (G.label b)) →
      r (G.label a) = r (G.label b) := by
  classical
  let f (x : V) : Option A :=
    if h : ∃ a, r (G.label a) = x then some h.choose else none
  have he (a : A) : ∃ b, f (r (G.label a)) = some b ∧ r (G.label b) = r (G.label a) := by
    have h : ∃ b, r (G.label b) = r (G.label a) := ⟨a,rfl⟩
    exact ⟨h.choose,dite_eq_left h,h.choose_spec⟩
  refine ⟨f,?_⟩
  intro a b hab
  obtain ⟨a',ha,ha'⟩ := he a
  obtain ⟨b',hb,hb'⟩ := he b
  have h := Option.some.inj (ha.symm.trans (hab.trans hb))
  rw [← ha', ← hb', h]

open Classical in
/-- Retain all original edges. The slots indexed by non-representatives
have capacity zero. -/
def joined (r : V → V) (root : V) : Graph A V (E ⊕ V) where
  label := G.label
  src := Sum.elim G.src id
  dst := Sum.elim G.dst (fun _ => r root)
  cap := Sum.elim G.cap (fun x => if r x = x then 1 else 0)
  nn := by
    rintro (e|x)
    · exact G.nn e
    · change (0 : ℝ) ≤ if r x = x then 1 else 0
      split <;> simp

theorem joined_linked (r : V → V) (root : V) (hr : ∀ x, (G.network hi).Linked x (r x))
    (hid : ∀ x, r (r x) = r x) :
    ∀ x y, ((G.joined r root).network hi).Linked x y := by
  have hsub (x y : V) (h : (G.network hi).Linked x y) :
      ((G.joined r root).network hi).Linked x y := by
    induction h with
    | refl x => exact .refl x
    | edge e he => exact Network.Linked.edge (G := (G.joined r root).network hi) (Sum.inl e) he
    | symm _ ih => exact ih.symm
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  have hroot (x : V) : ((G.joined r root).network hi).Linked x (r root) := by
    apply (hsub _ _ (hr x)).trans
    refine Network.Linked.edge (G := (G.joined r root).network hi) (Sum.inr (r x)) ?_
    simp [network,joined,hid]
  exact fun x y => (hroot x).trans (hroot y).symm

variable [Fintype V] [Fintype E]

theorem joined_cost_le (r : V → V) (root : V) (ρ : PM V) :
    cost G ρ ≤ cost (G.joined r root) ρ := by
  unfold cost
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg ((G.joined r root).nn _) (ρ.nn _ _))

theorem joined_glue_cost (r : V → V) (root : V) (hid : ∀ x, r (r x) = r x)
    (he : ∀ e, 0 < G.cap e → r (G.src e) = r (G.dst e)) (ρ : PM V) :
    cost (G.joined r root) (ρ.glue r) = cost G ρ := by
  unfold cost
  rw [Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine sum_congr rfl fun e _ => ?_
    change G.cap e * (ρ.glue r).d (G.src e) (G.dst e) = _
    rcases (G.nn e).eq_or_lt with h | h
    · simp [← h]
    · rw [ρ.glue_same r (he e h)]
  · refine sum_eq_zero fun x _ => ?_
    simp only [joined, Sum.elim_inr, id_eq]
    split
    next hx =>
      have hz := ρ.glue_zero r hid x root
      rw [hx] at hz
      rw [hz, mul_zero]
    next => exact zero_mul _

variable [Fintype A]

theorem joined_passes (r : V → V) (root : V) (hid : ∀ x, r (r x) = r x)
    (he : ∀ e, 0 < G.cap e → r (G.src e) = r (G.dst e))
    (y : A → A → ℝ) (hy : ∀ a b, r (G.label a) ≠ r (G.label b) → y a b = 0)
    (hp : passes (G.joined r root) y) : passes G y := by
  intro ρ
  have h := hp (ρ.glue r)
  rw [G.joined_glue_cost r root hid he] at h
  refine le_of_eq_of_le ?_ h
  unfold bill
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change _ = y a b * (ρ.glue r).d (G.label a) (G.label b)
  by_cases ha : r (G.label a) = r (G.label b)
  · rw [ρ.glue_same r ha]
  · rw [hy a b ha, zero_mul, zero_mul]

include hi in
/-- Connected reduction for metric tests. For demands supported on
same-code terminal pairs the auxiliary graph introduces no new feasible
demands. Every pseudometric costs at least as much on the auxiliary graph. -/
theorem exists_connected [Nonempty A] :
    ∃ (G' : Graph A V (E ⊕ V)) (c : V → Option A),
      G'.label = G.label ∧
      (∃ hi' : Function.Injective G'.label, ∀ x y, (G'.network hi').Linked x y) ∧
      (∀ ρ, cost G ρ ≤ cost G' ρ) ∧
      (∀ e, 0 < G.cap e → c (G.src e) = c (G.dst e)) ∧
      ∀ y, (∀ a b, c (G.label a) ≠ c (G.label b) → y a b = 0) → passes G' y → passes G y := by
  let root := G.label (Classical.choice ‹Nonempty A›)
  have : Nonempty V := ⟨root⟩
  obtain ⟨r,hr,hr'⟩ := G.exists_representatives hi
  have hid (x : V) := (hr' _ _ (hr x)).symm
  have he (e : E) (hp : 0 < G.cap e) : r (G.src e) = r (G.dst e) := hr' _ _ (.edge e hp)
  obtain ⟨f,hf⟩ := G.exists_code r
  refine ⟨G.joined r root,fun x => f (r x),rfl,⟨hi,G.joined_linked hi r root hr hid⟩,
    G.joined_cost_le r root,fun e hp => congrArg f (he e hp),?_⟩
  intro y hy
  exact G.joined_passes r root hid he y (fun a b h => hy a b (fun h' => h (hf a b h')))

end Graph
end FlowLift
end

#print axioms FlowLift.PM.glue_same
#print axioms FlowLift.PM.glue_zero
#print axioms FlowLift.Graph.joined_glue_cost
#print axioms FlowLift.Graph.exists_connected
