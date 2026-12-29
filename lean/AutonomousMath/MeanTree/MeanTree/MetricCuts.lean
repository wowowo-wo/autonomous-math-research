import MeanTree.Metric
import MeanTree.Hierarchy

/-! # Distances as weighted sums over nested cuts

The edge above a cluster has length equal to its height minus its
parent's height. The sum on the common ancestor chain recovers a
similarity. For a tree distance, summing the lengths of the separating
edges recovers the distance itself.
-/

namespace MeanTree

open scoped Classical
open Finset
noncomputable section

variable {X : Type} {s d : Kernel X} {V : Finset (Set X × ℝ)}
  {p q : Set X × ℝ}

def ancestors (V : Finset (Set X × ℝ)) (p : Set X × ℝ) := V.filter (fun q => p.1 ⊆ q.1)

def stem (V : Finset (Set X × ℝ)) (p : Set X × ℝ) := (ancestors V p).erase p

def edgeLength (V : Finset (Set X × ℝ)) (p : Set X × ℝ) : ℝ :=
  p.2 - if h : (stem V p).Nonempty then
    ((stem V p).image Prod.snd).max' (h.image _)
  else 0

theorem mem_ancestors : q ∈ ancestors V p ↔ q ∈ V ∧ p.1 ⊆ q.1 := mem_filter

theorem mem_stem : q ∈ stem V p ↔ q ≠ p ∧ q ∈ V ∧ p.1 ⊆ q.1 :=
  mem_erase.trans (and_congr_right fun _ => mem_ancestors)

theorem Represents.edge_nn (rep : Represents s V) (hp : p ∈ V) (nn : 0 ≤ p.2) :
    0 ≤ edgeLength V p := by
  apply sub_nonneg.mpr
  split
  · apply max'_le
    intro a h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨_,hv,sub⟩ := mem_stem.mp hq
    exact rep.height _ hp _ hv sub
  exact nn

/-- The parent is the highest strict ancestor. -/
theorem Represents.parent (rep : Represents s V) (hp : p ∈ V) (ne : p.1.Nonempty)
    (above : (stem V p).Nonempty) :
    ∃ q ∈ stem V p, ancestors V q = stem V p ∧ edgeLength V p = p.2 - q.2 ∧ q.2 < p.2 := by
  obtain ⟨q,hq,best⟩ := exists_max_image _ Prod.snd above
  obtain ⟨neq,hv,sub⟩ := mem_stem.mp hq
  obtain ⟨x,hx⟩ := ne
  have strict : ¬ q.1 ⊆ p.1 := fun h =>
    neq (Prod.ext (Set.Subset.antisymm h sub)
      (le_antisymm (rep.height p hp q hv sub) (rep.height q hv p hp h)))
  refine ⟨q,hq,?_,?_,lt_of_not_ge fun h => strict (rep.nested p hp q hv h x hx (sub hx))⟩
  · ext u
    rw [mem_ancestors, mem_stem]
    constructor
    · rintro ⟨hu,inc⟩
      exact ⟨fun e => strict (e ▸ inc),hu,sub.trans inc⟩
    intro h
    obtain ⟨neq,hu,inc⟩ := h
    exact ⟨hu,rep.nested u hu q hv (best u (mem_stem.mpr ⟨neq,hu,inc⟩)) x (inc hx) (sub hx)⟩
  rw [edgeLength, dite_eq_left above]
  congr 1
  refine (max'_eq_iff _ _ _).mpr ⟨mem_image_of_mem _ hq, ?_⟩
  intro a h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact best u hu

theorem Represents.depth (rep : Represents s V) (hp : p ∈ V) (ne : p.1.Nonempty) :
    ∑ q ∈ ancestors V p, edgeLength V q = p.2 := by
  induction n : (ancestors V p).card using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    have self : p ∈ ancestors V p := mem_ancestors.mpr ⟨hp,Set.Subset.rfl⟩
    rw [← sum_erase_add _ _ self]
    change ∑ q ∈ stem V p, edgeLength V q + _ = _
    by_cases above : (stem V p).Nonempty
    · obtain ⟨q,hq,eq,e,_⟩ := rep.parent hp ne above
      obtain ⟨_,hv,sub⟩ := mem_stem.mp hq
      have lt : (ancestors V q).card < k := by
        rw [eq, ← n]
        exact card_erase_lt_of_mem self
      rw [← eq, ih _ lt hv (ne.mono sub) rfl, e]
      ring
    rw [edgeLength, dite_eq_right above, not_nonempty_iff_eq_empty.mp above, sum_empty, zero_add, sub_zero]

theorem Represents.common (rep : Represents s V) (x y : X) :
    s x y = ∑ q ∈ V, if x ∈ q.1 ∧ y ∈ q.1 then edgeLength V q else 0 := by
  obtain ⟨p,hp,hx,hy,e,top⟩ := rep.pair x y
  have eq : V.filter (fun q => x ∈ q.1 ∧ y ∈ q.1) = ancestors V p := by
    ext q
    rw [mem_filter, mem_ancestors]
    refine and_congr_right fun hq => ⟨fun h => ?_, fun h => ⟨h hx,h hy⟩⟩
    exact rep.nested q hq p hp (top q hq h.1 h.2) x h.1 hx
  rw [← sum_filter, eq, rep.depth hp ⟨x,hx⟩, e]

theorem Represents.separating (rep : Represents s V) (x y : X) :
    attachment s x y = ∑ q ∈ V, if x ∈ q.1 ↔ y ∈ q.1 then 0 else edgeLength V q := by
  unfold attachment
  rw [rep.common x x, rep.common y y, rep.common x y, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases a : x ∈ q.1 <;> by_cases b : y ∈ q.1 <;> simp [a,b,two_mul]

theorem TreePseudo.product_ultra (hd : TreePseudo d) (r : X) : Ultra (productAt d r) := by
  intro x y z
  have h := hd.four x y z r
  rw [← sub_nonpos]
  apply le_trans (le_max_left _ 0)
  change defect (productAt d r) x y z ≤ 0
  rw [prod_defect _ hd.symm, hd.symm z x, add_comm (d y z),
    max_comm (d x r + d y z), max_eq_right (sub_nonpos.mpr h), zero_div]

/-- A finite four-point pseudometric has a rooted representation with
at most twice the number of labels minus one vertices. -/
theorem TreePseudo.cuts [Fintype X] (hd : TreePseudo d) (r : X) :
    ∃ V : Finset (Set X × ℝ), V.card + 1 ≤ 2 * Fintype.card X ∧
      Represents (productAt d r) V ∧ (Set.univ, (0:ℝ)) ∈ V ∧
      (∀ p ∈ V, 0 ≤ edgeLength V p) ∧
      ∀ x y, d x y = ∑ q ∈ V, if x ∈ q.1 ↔ y ∈ q.1 then 0 else edgeLength V q := by
  let s := productAt d r
  have hs : Similar s (∑ x, d x r) := by
    have u (x) : d x r ≤ ∑ x, d x r := single_le_sum (fun y _ => hd.nn y r) (mem_univ x)
    refine ⟨?_,fun x y => div_nonneg (sub_nonneg.mpr (hd.tri x y r)) (by norm_num),?_⟩
    · intro x y
      unfold s productAt
      rw [hd.symm x y, add_comm]
    intro x y
    unfold s productAt
    linarith only [u x, u y, hd.nn x y]
  have ul := hd.product_ultra r
  have rep := represented hs ul
  refine ⟨nodes s univ, ?_,rep,?_,?_,?_⟩
  · simpa only [card_univ] using nodes_size hs ul univ ⟨r,mem_univ _⟩
  · have zero : s r r = 0 := by simp [s, productAt, hd.diag]
    have eq : node s r r = (Set.univ, (0:ℝ)) := by
      refine Prod.ext ?_ zero
      ext x
      change s r r ≤ s r x ↔ x ∈ Set.univ
      rw [zero]
      exact iff_of_true (hs.nn _ _) (Set.mem_univ _)
    exact eq ▸ node_mem s (mem_univ r) (mem_univ r)
  · intro p hp
    apply rep.edge_nn hp
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hp
    exact hs.nn x y
  intro x y
  rw [← rep.separating]
  unfold attachment s productAt
  rw [hd.diag, hd.diag]
  ring

end
end MeanTree
