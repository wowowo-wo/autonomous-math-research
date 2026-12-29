import HubLabels.Budget
import HubLabels.Depth

/-! Charging the first queries in a connected region against an arbitrary
comparison order. We record the separated sides explicitly, so a split
with empty separator can also account for disconnected subproblems. -/
namespace HubLabels
open Finset
variable {V : Type*}

def Balanced (G : SimpleGraph V) (w : V → ℝ) (N Y : Finset V) : Prop := by
  classical
  exact ∀ U, Piece G (N \ Y) U → 2 * price w U ≤ price w N

variable [Fintype V]
noncomputable def demand (G : SimpleGraph V) (w : V → ℝ) (s : Rank V) (v : V) : ℝ := by
  classical
  exact price w (univ.filter fun x => v ∈ hubs G univ s.val x)

noncomputable def heavy (d : V → ℝ) (w : V → ℝ) (N : Finset V) :=
  N.filter fun v => price w N ≤ 2*d v

noncomputable def totalCost (G : SimpleGraph V) (c w : V → ℝ) (r : Rank V) (N : Finset V) :=
  ∑ x ∈ N, w x * price c (hubs G N r.val x)

theorem demand_balance (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ x, 0 < w x)
    (s : Rank V) (N : Finset V) :
    Balanced G w N (heavy (demand G w s) w N) := by
  classical
  intro U piece
  obtain ⟨v,hv,all⟩ := piece.joined.shared piece.ne (subset_univ U) s.val
  have d : price w U ≤ demand G w s v := by
    apply price_mono hw
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,all x hx⟩
  obtain ⟨vn,n⟩ := mem_sdiff.mp (piece.sub hv)
  have h : ¬ price w N ≤ 2*demand G w s v := fun e => n (mem_filter.mpr ⟨vn,e⟩)
  linarith

theorem total_demand (G : SimpleGraph V) (c w : V → ℝ) (s : Rank V) :
    ∑ v, c v * demand G w s v = ∑ x, w x * score G c s x := by
  classical
  simp only [demand, price, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [score, price, mul_sum]
  have a := sum_filter (s := (univ : Finset V)) (p := fun v => v ∈ hubs G univ s.val x)
    (f := fun v => w x * c v)
  rw [show (univ.filter fun v => v ∈ hubs G univ s.val x) = hubs G univ s.val x by ext; simp] at a
  rw [a]
  simp_rw [mul_comm (w x)]

variable [DecidableEq V]

structure Split (G : SimpleGraph V) (r : Rank V) (N A B S : Finset V) : Prop where
  cover : N = S ∪ (A ∪ B)
  sides : Disjoint A B
  ds : Disjoint S (A ∪ B)
  closeA : ClosedIn G (N \ S) A
  closeB : ClosedIn G (N \ S) B
  first : ∀ x ∈ S, ∀ y ∈ N \ S, r.val x < r.val y

inductive Dissection (G : SimpleGraph V) (c w : V → ℝ) (f : ℝ) (r : Rank V) :
    Finset V → Prop where
  | empty : Dissection G c w f r ∅
  | split {N A B S : Finset V} (h : Split G r N A B S)
      (heavySide : price w B ≤ price w A)
      (ratio : ∀ Y ⊆ N, Balanced G w N Y →
        (price w N)^2 * price c S ≤
          f * (price w N - price w A) * (price w N - price w B) * price c Y)
      (left : Dissection G c w f r A) (right : Dissection G c w f r B) :
      Dissection G c w f r N

end HubLabels
