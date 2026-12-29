import Hierarchy.Rows
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Combining weighted orders

For a fixed order its actual hub prices serve as individual bounds for
each smaller piece. Gluing these bounds and summing them with the row
weights yields the total cost of a deletion or a split.
-/

namespace Hierarchy

open Finset

variable {V : Type*}

/-- Weighted cost of the canonical rows of an order on `N`. -/
noncomputable def load (G : SimpleGraph V) (w c : V → ℝ) (N : Finset V) (r : V → ℕ) : ℝ :=
  ∑ x ∈ N, w x * price c (hubs G N r x)

/-- There is an order of `N` whose weighted cost is at most `a`. -/
def Achieve (G : SimpleGraph V) (w c : V → ℝ) (N : Finset V) (a : ℝ) : Prop :=
  ∃ r : V → ℕ, Set.InjOn r (↑N : Set V) ∧ load G w c N r ≤ a

variable {G : SimpleGraph V} {w c : V → ℝ} {N U A B : Finset V} {a b : ℝ}

theorem Achieve.mono (h : Achieve G w c N a) (hab : a ≤ b) : Achieve G w c N b := by
  obtain ⟨r, hr, hcost⟩ := h
  exact ⟨r, hr, hcost.trans hab⟩

private theorem sum_bounds {f : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : GoodOrder G N c f) (ha : (∑ x ∈ N, w x * f x) ≤ a) :
    Achieve G w c N a := by
  obtain ⟨r, hr, hcost⟩ := h
  exact ⟨r, hr, le_trans (sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (hcost x hx) (hw x)) ha⟩

private theorem local_order {f : V → ℝ} {r : V → ℕ} (hc : ∀ x, 0 < c x)
    (hs : U ⊆ N) (hr : Set.InjOn r (↑N : Set V))
    (hf : ∀ x ∈ U, price c (hubs G N r x) ≤ f x) : GoodOrder G U c f := by
  refine ⟨r, hr.mono (fun _ h => hs h), fun x hx => le_trans ?_ (hf x hx)⟩
  apply price_mono (fun y => (hc y).le)
  intro v hv
  obtain ⟨hvU, p⟩ := hubs_mem.mp hv
  exact hubs_mem.mpr ⟨hs hvU, p.mono (filter_subset_filter _ hs)⟩

private theorem hubs_off (G : SimpleGraph V) (r : V → ℕ) {x : V} (hx : x ∉ U) :
    hubs G U r x = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun y hy => hx ?_
  exact (mem_filter.mp (hubs_mem.mp hy).2.left).1

variable [Fintype V]

/-- If the row weights on the region vanish, any order has cost zero. -/
theorem Achieve.zero (hw : ∀ x, 0 ≤ w x) (hn : price w N = 0) :
    Achieve G w c N 0 := by
  obtain ⟨r, hr, _⟩ := refine_levels (fun _ : V => 0)
  refine ⟨r, hr.injOn, le_of_eq (sum_eq_zero ?_)⟩
  intro x hx
  have hle : w x ≤ price w N := single_le_sum (fun y _ => hw y) hx
  rw [le_antisymm (hle.trans_eq hn) (hw x), zero_mul]

variable [DecidableEq V]

/-- Query all vertices of `N \ U` first and charge their price to every row.
Only the rows of `U` have further costs. -/
theorem Achieve.delete (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < c x)
    (hs : U ⊆ N) (h : Achieve G w c U a) :
    Achieve G w c N (price w N * price c (N \ U) + a) := by
  obtain ⟨r, hr, hcost⟩ := h
  let f (x : V) := price c (N \ U) + price c (hubs G U r x)
  have order : GoodOrder G N c f := by
    apply delete_order (S := N \ U) hc sdiff_subset
    · intro x hx
      simp [f, hubs_off G r (mem_sdiff.mp hx).2, price]
    · rw [Finset.sdiff_sdiff_eq_self hs]
      intro T ht
      exact local_order hc ht.sub hr (fun x _ => by simp [f])
  have he : (∑ x ∈ N, w x * price c (hubs G U r x)) = load G w c U r := by
    symm
    apply sum_subset hs
    intro x _ hx
    simp [hubs_off G r hx, price]
  apply sum_bounds hw order
  simp only [f, mul_add, sum_add_distrib, he, ← sum_mul]
  exact add_le_add_right hcost _

/-- No route crosses between edge-disconnected parts, so their weighted
costs add without a deletion charge. -/
theorem Achieve.split (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 < c x)
    (hd : Disjoint A B) (hn : N = A ∪ B)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (ha : Achieve G w c A a) (hb : Achieve G w c B b) :
    Achieve G w c N (a + b) := by
  subst N
  obtain ⟨r, hr, hcostA⟩ := ha
  obtain ⟨s, hs, hcostB⟩ := hb
  let f (x : V) := if x ∈ A then price c (hubs G A r x) else price c (hubs G B s x)
  have closed : ClosedIn G (A ∪ B) A := by
    intro x hx y hy e
    exact (mem_union.mp hy).resolve_right (fun hyB => hsep x hx y hyB e)
  have order : GoodOrder G (A ∪ B) c f := by
    apply pieces_order hc
    intro T ht
    by_cases hit : Disjoint T A
    · have hsub : T ⊆ B := fun x hx =>
        (mem_union.mp (ht.sub hx)).resolve_left (disjoint_left.mp hit hx)
      exact local_order hc hsub hs (fun x hx => by simp [f, disjoint_left.mp hit hx])
    · obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.mp hit
      have hsub : T ⊆ A := fun y hy =>
        closed.follow hxA ((ht.joined x hx y hy).mono ht.sub)
      exact local_order hc hsub hr (fun y hy => by simp [f, hsub hy])
  apply sum_bounds hw order
  rw [sum_union hd]
  refine le_trans ?_ (add_le_add hcostA hcostB)
  apply add_le_add
  · exact sum_le_sum fun x hx => by simp [f, hx]
  · exact sum_le_sum fun y hy => by simp [f, disjoint_right.mp hd hy]

end Hierarchy
