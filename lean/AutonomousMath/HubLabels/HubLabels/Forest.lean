import HubLabels.Depth
import HubLabels.Join

/-! We specify a rooted forest by its ancestor sets, counting each
vertex as its own ancestor. In an elimination forest the endpoints
of each graph edge must be comparable. -/
namespace HubLabels
variable {V : Type*}

structure Elimination (G : SimpleGraph V) (a : V → Finset V) : Prop where
  refl : ∀ x, x ∈ a x
  trans : ∀ {x y}, y ∈ a x → a y ⊆ a x
  antisymm : ∀ {x y}, y ∈ a x → x ∈ a y → x = y
  chain : ∀ {x y z}, y ∈ a x → z ∈ a x → y ∈ a z ∨ z ∈ a y
  edge : ∀ {x y}, G.Adj x y → x ∈ a y ∨ y ∈ a x

open Finset
variable [Fintype V] {G : SimpleGraph V} {r : Rank V} {x y z : V}

noncomputable def ancestors (G : SimpleGraph V) (r : Rank V) (x : V) := hubs G univ r.val x

theorem mem_anc : y ∈ ancestors G r x ↔
    Route G (univ.filter fun v => r.val y ≤ r.val v) x y := by
  simp only [ancestors,hubs_mem,mem_univ,true_and]

theorem earlier (h : y ∈ ancestors G r x) : r.val y ≤ r.val x :=
  (mem_filter.mp (mem_anc.mp h).left).2

theorem threshold_shift {a b : ℕ}
    (p : Route G (univ.filter fun v => b ≤ r.val v) x y) (le : a ≤ b) :
    Route G (univ.filter fun v => a ≤ r.val v) x y := by
  apply p.mono
  exact fun v m => mem_filter.mpr ⟨mem_univ _,le.trans (mem_filter.mp m).2⟩

theorem ancestor_chain (hy : y ∈ ancestors G r x) (hz : z ∈ ancestors G r x)
    (le : r.val y ≤ r.val z) : y ∈ ancestors G r z :=
  mem_anc.mpr ((threshold_shift (mem_anc.mp hz).symm le).trans (mem_anc.mp hy))

theorem ancestor_edge (e : G.Adj x y) (le : r.val y ≤ r.val x) : y ∈ ancestors G r x :=
  mem_anc.mpr (.step (.start (mem_filter.mpr ⟨mem_univ _,le⟩)) e
    (mem_filter.mpr ⟨mem_univ _,le_refl _⟩))

theorem order_forest (G : SimpleGraph V) (r : Rank V) : Elimination G (ancestors G r) where
  refl _ := mem_anc.mpr (.start (mem_filter.mpr ⟨mem_univ _,le_rfl⟩))
  trans h _ hz := mem_anc.mpr ((threshold_shift (mem_anc.mp h) (earlier hz)).trans (mem_anc.mp hz))
  antisymm h g := r.property (le_antisymm (earlier g) (earlier h))
  chain {_x y z} a b := (le_total (r.val y) (r.val z)).imp
    (ancestor_chain a b) (ancestor_chain b a)
  edge {x y} e := (le_total (r.val x) (r.val y)).imp (ancestor_edge e.symm) (ancestor_edge e)


/-- Ranking by the number of ancestors, with arbitrary tie breaking, can
only remove vertices from the ancestor sets. -/
theorem forest_order {a : V → Finset V} (h : Elimination G a) :
    ∃ r : Rank V, ∀ x, ancestors G r x ⊆ a x := by
  obtain ⟨p,hp,levels⟩ := refine_levels (fun x => (a x).card)
  refine ⟨⟨p,hp⟩,fun x y m => ?_⟩
  have path : Route G (univ.filter fun v => p y ≤ p v) y x := (mem_anc.mp m).symm
  clear m
  induction path with
  | start => exact h.refl _
  | @step u v _ e hv ih =>
    rcases h.edge e with up|down
    · exact h.trans up ih
    rcases h.chain ih down with done|rev
    · exact done
    have eq := eq_of_subset_of_card_le (h.trans rev) (levels _ _ (mem_filter.mp hv).2)
    exact eq ▸ h.refl _

def ForestBound (G : SimpleGraph V) (c : V → ℝ) (D : ℝ) : Prop :=
  ∃ a, Elimination G a ∧ ∀ x, price c (a x) ≤ D

theorem forest_iff (G : SimpleGraph V) (c : V → ℝ) (hc : ∀ x, 0 < c x) (D : ℝ) :
    ForestBound G c D ↔ ∃ r : Rank V, ∀ x, score G c r x ≤ D := by
  constructor
  · rintro ⟨a,h,b⟩
    obtain ⟨r,u⟩ := forest_order h
    exact ⟨r,fun x => (sum_le_sum_of_subset_of_nonneg (u x) fun y _ _ => (hc y).le).trans (b x)⟩
  rintro ⟨r,b⟩
  exact ⟨ancestors G r,order_forest G r,b⟩

end HubLabels
