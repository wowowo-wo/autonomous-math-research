import Hierarchy.Search
import Hierarchy.Floor
import Hierarchy.Weighted
import Hierarchy.Canonical

/-!
# A single elimination order for every row

Divide each canonical row cost by the price of the supplied label. A
zero-length route forces that label to contain its owner, so division is safe.
The weighted inequality applied to rescaled weights controls the weighted
mean of these ratios by 20289.

We reuse two arguments of the weighted treedepth reduction in result 023.
The multiplicative weights lemmas in `Weights` produce a uniform list with
mean ratio at most 40580 at each vertex. The component search theorem in
`Search` rounds this list to one order at a further factor of 200. Its proof
uses `Scales`, `Budget`, `Scale`, `Hood`, `Prefix`, `Retain`, `Cut`, and `Round`
with the same finite graph and row definitions used for the weighted proof.

The uniform floor in `Floor` bounds the list length solely in terms of
the number of vertices. The running time is analyzed in the paper.
-/

namespace Hierarchy

open Finset

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

/-- One order controls the canonical row price at every vertex of a finite
graph, given labels meeting every route in an entry common to its endpoints. -/
theorem one_order (G : SimpleGraph V) (L : V → Finset V) (c : V → ℝ)
    (hc : ∀ x, 0 < c x)
    (cov : ∀ x y, ¬ Route G (univ \ (L x ∩ L y)) x y) :
    ∃ r : V → ℕ, Function.Injective r ∧
      ∀ x, price c (hubs G univ r x) ≤ 8116000 * price c (L x) := by
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨fun _ => 0, Function.injective_of_subsingleton _, fun x => isEmptyElim x⟩
  have hpaths : AllPaths G L := cov
  let b (x : V) := price c (L x)
  have hb (x : V) : 0 < b x :=
    (hc x).trans_le (single_le_sum (fun y _ => (hc y).le) (hpaths.self_mem x))
  let a (r : Rank V) (x : V) := score G c r x / b x
  have ha (r : Rank V) (x : V) : 0 ≤ a r x :=
    div_nonneg (price_nn (fun y => (hc y).le) _) (hb x).le
  -- Rescale the weights by the supplied row prices before choosing an order.
  have choose (w : V → ℝ) (hw : ∀ x, 0 < w x) :
      ∃ r : Rank V, ∑ x, w x * a r x ≤ 20289 * ∑ x, w x := by
    let d (x : V) := w x / b x
    have hd (x : V) : 0 ≤ d x := (div_pos (hw x) (hb x)).le
    obtain ⟨r, hr, hcost⟩ := weighted G L d c hd hc (hpaths.covers d univ)
    rw [coe_univ, Set.injOn_univ] at hr
    refine ⟨⟨r, hr⟩, ?_⟩
    have hcancel : (∑ x, d x * price c (L x)) = ∑ x, w x :=
      sum_congr rfl fun x _ => div_mul_cancel₀ (w x) (hb x).ne'
    rw [hcancel] at hcost
    refine le_trans (le_of_eq ?_) hcost
    apply sum_congr rfl
    intro x _
    unfold d a score
    rw [← mul_div_assoc, div_mul_eq_mul_div]
  obtain ⟨r, μ, hμ, hμ1, havg⟩ := ratio_list a ha choose
  obtain ⟨σ, hσ⟩ := component_search G c μ (fun i => (r i).val) hc hμ hμ1
  refine ⟨σ.val, σ.property, fun x => (hσ x).trans ?_⟩
  have hmean : (∑ i, μ i * score G c (r i) x) ≤ 40580 * b x := by
    apply (div_le_iff₀ (hb x)).mp
    rw [sum_div]
    simpa only [a, ← mul_div_assoc] using havg x
  exact (mul_le_mul_of_nonneg_left hmean (by norm_num : (0 : ℝ) ≤ 200)).trans_eq
    (by rw [← mul_assoc]; norm_num [b])

end Hierarchy
