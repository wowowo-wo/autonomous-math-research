import Hierarchy.Price
import Hierarchy.Round
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Separating a source set from a varying sink set

The source side `Z` avoids all sinks. To isolate it, delete its outer boundary
and the sources outside it. Taking the minimum over source sides gives the
submodular function needed for rounding.
-/

namespace Hierarchy

open Finset

variable {V : Type*} [DecidableEq V]

/-- Minimum price of a separator specified by a source side in `W` avoiding `B`.
Vertices of either terminal set may be deleted. -/
noncomputable def reachCost (nbr : Finset V → Finset V) (W : Finset V) (c : V → ℝ)
    (R B : Finset V) : ℝ :=
  (W \ B).powerset.inf' (powerset_nonempty _) (fun Z => price c ((nbr Z ∪ R) \ Z))

section

variable {nbr : Finset V → Finset V} {W : Finset V} {c : V → ℝ}

theorem reachCost_le {R B Z : Finset V} (hZ : Z ⊆ W) (hd : Disjoint Z B) :
    reachCost nbr W c R B ≤ price c ((nbr Z ∪ R) \ Z) :=
  inf'_le (fun U => price c ((nbr U ∪ R) \ U))
    (mem_powerset.mpr (subset_sdiff.mpr ⟨hZ, hd⟩))

theorem reachCost_attained (nbr : Finset V → Finset V) (W : Finset V) (c : V → ℝ)
    (R B : Finset V) :
    ∃ Z ⊆ W, Disjoint Z B ∧ reachCost nbr W c R B = price c ((nbr Z ∪ R) \ Z) := by
  obtain ⟨Z, hZ, he⟩ := exists_mem_eq_inf' (powerset_nonempty (W \ B))
    (fun Z => price c ((nbr Z ∪ R) \ Z))
  exact ⟨Z, (subset_sdiff.mp (mem_powerset.mp hZ)).1,
    (subset_sdiff.mp (mem_powerset.mp hZ)).2, he⟩

theorem reachCost_zero (hc : ∀ x, 0 ≤ c x) (hW : ∀ Z, nbr Z ⊆ W)
    (R : Finset V) (hR : R ⊆ W) : reachCost nbr W c R ∅ = 0 := by
  apply le_antisymm
  · have h := reachCost_le (nbr := nbr) (c := c) (R := R) (Subset.refl W)
      (disjoint_empty_right _)
    rw [sdiff_eq_empty_iff_subset.mpr (union_subset (hW W) hR)] at h
    simpa [price] using h
  · obtain ⟨Z, _, _, he⟩ := reachCost_attained nbr W c R ∅
    rw [he]
    exact sum_nonneg fun x _ => hc x

theorem reachCost_mono (nbr : Finset V → Finset V) (W : Finset V) (c : V → ℝ)
    (R : Finset V) : Monotone (reachCost nbr W c R) := by
  intro A B hAB
  obtain ⟨Z, hZ, hd, he⟩ := reachCost_attained nbr W c R B
  rw [he]
  exact reachCost_le hZ (disjoint_of_subset_right hAB hd)

omit [DecidableEq V] in
private theorem price_mono_pos_of_nonneg (hc : ∀ x, 0 ≤ c x) {S T : Finset V} (h : S ⊆ T) :
    price c S ≤ price c T :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hc x)

/-- The cost of a fixed source side is submodular. Adding back its own
price leaves the price of its closed neighborhood together with the sources. -/
private theorem side_submodular (hc : ∀ x, 0 ≤ c x)
    (hZ : ∀ Z, Z ⊆ W → Z ⊆ nbr Z) (hu : ∀ Z Y, nbr (Z ∪ Y) = nbr Z ∪ nbr Y)
    (R : Finset V) {X Y : Finset V} (hX : X ⊆ W) (hY : Y ⊆ W) :
    price c ((nbr (X ∩ Y) ∪ R) \ (X ∩ Y)) + price c ((nbr (X ∪ Y) ∪ R) \ (X ∪ Y))
      ≤ price c ((nbr X ∪ R) \ X) + price c ((nbr Y ∪ R) \ Y) := by
  have hmono {A B : Finset V} (h : A ⊆ B) : nbr A ⊆ nbr B := by
    rw [← union_eq_right, ← hu, union_eq_right.mpr h]
  have hinc : nbr (X ∩ Y) ∪ R ⊆ (nbr X ∪ R) ∩ (nbr Y ∪ R) := by
    rw [← inter_union_distrib_right]
    exact union_subset_union (subset_inter (hmono inter_subset_left) (hmono inter_subset_right))
      (Subset.refl _)
  have hsplit (Z : Finset V) (h : Z ⊆ W) :
      price c ((nbr Z ∪ R) \ Z) + price c Z = price c (nbr Z ∪ R) :=
    sum_sdiff ((hZ Z h).trans subset_union_left)
  have hmod : price c (X ∪ Y) + price c (X ∩ Y) = price c X + price c Y :=
    sum_union_inter
  have hmod' : price c (nbr (X ∪ Y) ∪ R) + price c ((nbr X ∪ R) ∩ (nbr Y ∪ R))
      = price c (nbr X ∪ R) + price c (nbr Y ∪ R) := by
    rw [hu, union_union_distrib_right]
    exact sum_union_inter
  linarith only [hmod, hmod', price_mono_pos_of_nonneg hc hinc, hsplit X hX, hsplit Y hY,
    hsplit _ (union_subset hX hY), hsplit (X ∩ Y) (inter_subset_left.trans hX)]

/-- Intersecting the two minimizing sides avoids both sink sets. Their
union still avoids the common sinks. -/
theorem reachCost_submodular (hc : ∀ x, 0 ≤ c x)
    (hZ : ∀ Z, Z ⊆ W → Z ⊆ nbr Z) (hu : ∀ Z Y, nbr (Z ∪ Y) = nbr Z ∪ nbr Y)
    (R A B : Finset V) :
    reachCost nbr W c R (A ∪ B) + reachCost nbr W c R (A ∩ B)
      ≤ reachCost nbr W c R A + reachCost nbr W c R B := by
  obtain ⟨X, hX, hdX, hx⟩ := reachCost_attained nbr W c R A
  obtain ⟨Y, hY, hdY, hy⟩ := reachCost_attained nbr W c R B
  have hi : Disjoint (X ∩ Y) (A ∪ B) := disjoint_union_right.mpr
    ⟨disjoint_of_subset_left inter_subset_left hdX, disjoint_of_subset_left inter_subset_right hdY⟩
  have hu' : Disjoint (X ∪ Y) (A ∩ B) := disjoint_union_left.mpr
    ⟨disjoint_of_subset_right inter_subset_left hdX, disjoint_of_subset_right inter_subset_right hdY⟩
  rw [hx, hy]
  refine le_trans ?_ (side_submodular hc hZ hu R hX hY)
  exact add_le_add (reachCost_le (inter_subset_left.trans hX) hi)
    (reachCost_le (union_subset hX hY) hu')

variable {q : ℝ} {F : Finset V → Finset V}

/-- Take a minimum separator. Its critical component cannot straddle the
source side. If it lies outside, it avoids the sources and is therefore
contained in the original critical component. -/
theorem reachCost_sep (hW : ∀ Z, nbr Z ⊆ W)
    (hF : ∀ S, S ⊆ W → price c S ≤ 13 * q → F S ⊆ W ∧ Disjoint (F S) S)
    (hnest : ∀ Y R, Y ⊆ W → R ⊆ W → price c Y ≤ 13 * q → price c R ≤ 13 * q →
      Disjoint (F Y) R → F Y ⊆ F R)
    (hconn : ∀ S, S ⊆ W → price c S ≤ 13 * q → ∀ Z, Z ⊆ W →
      Disjoint (F S) (nbr Z \ Z) → F S ⊆ Z ∨ Disjoint (F S) Z)
    (R B : Finset V) (hR : R ⊆ W) (_hB : B ⊆ W) (hpR : price c R ≤ 13 * q)
    (hdR : Disjoint (F R) B) (hcost : reachCost nbr W c R B ≤ 13 * q) :
    ∃ Y ⊆ W, price c Y ≤ reachCost nbr W c R B ∧ Disjoint (F Y) B := by
  obtain ⟨Z, hZ, hdZ, he⟩ := reachCost_attained nbr W c R B
  let Y := (nbr Z ∪ R) \ Z
  have hY : Y ⊆ W := sdiff_subset.trans (union_subset (hW Z) hR)
  have hpY : price c Y ≤ 13 * q := he.ge.trans hcost
  have hdY := (hF Y hY hpY).2
  refine ⟨Y, hY, he.ge, ?_⟩
  have hd : Disjoint (F Y) (nbr Z \ Z) :=
    disjoint_of_subset_right (sdiff_subset_sdiff subset_union_left (Subset.refl _)) hdY
  rcases hconn Y hY hpY Z hZ hd with hi | ho
  · exact disjoint_of_subset_left hi hdZ
  · have hYR : Disjoint (F Y) R := by
      refine disjoint_left.mpr fun x hx hxR => disjoint_left.mp hdY hx ?_
      exact mem_sdiff.mpr ⟨mem_union_right _ hxR, disjoint_left.mp ho hx⟩
    exact disjoint_of_subset_left (hnest Y R hY hR hpY hpR hYR) hdR

/-- Using the critical component itself as source side charges only the
test cut and the sources outside the component. -/
theorem reachCost_cut (hc : ∀ x, 0 ≤ c x)
    (hF : ∀ S, S ⊆ W → price c S ≤ 13 * q → F S ⊆ W ∧ Disjoint (F S) S)
    (hclose : ∀ S, S ⊆ W → price c S ≤ 13 * q → nbr (F S) ⊆ F S ∪ S)
    (R B S : Finset V) (_hR : R ⊆ W) (_hB : B ⊆ W) (hS : S ⊆ W)
    (hpS : price c S ≤ 13 * q) :
    reachCost nbr W c R (B \ F S) ≤ price c S + price c (R \ F S) := by
  refine (reachCost_le (hF S hS hpS).1 disjoint_sdiff).trans ?_
  have hinc : (nbr (F S) ∪ R) \ F S ⊆ S ∪ (R \ F S) := by
    intro x hx
    obtain ⟨h, hxF⟩ := mem_sdiff.mp hx
    rcases mem_union.mp h with hn | hr
    · exact mem_union_left _ ((mem_union.mp (hclose S hS hpS hn)).resolve_left hxF)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hr, hxF⟩)
  refine (price_mono_pos_of_nonneg hc hinc).trans ?_
  have hmod : price c (S ∪ (R \ F S)) + price c (S ∩ (R \ F S)) =
      price c S + price c (R \ F S) := sum_union_inter
  have hn : 0 ≤ price c (S ∩ (R \ F S)) := sum_nonneg fun x _ => hc x
  exact (le_add_of_nonneg_right hn).trans_eq hmod

end

/-- Round a distribution of cuts using closed neighborhoods and the
connectedness of the critical components. -/
theorem roundCuts_of_nbr {ι : Type*} [Fintype ι]
    (W : Finset V) (c : V → ℝ) (q : ℝ) (F nbr : Finset V → Finset V)
    (w : ι → ℝ) (Q : ι → Finset V)
    (hc : ∀ x, 0 ≤ c x) (hq : 0 < q) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hQ : ∀ i, Q i ⊆ W ∧ price c (Q i) ≤ q)
    (hF : ∀ S, S ⊆ W → price c S ≤ 13 * q → F S ⊆ W ∧ Disjoint (F S) S)
    (hnest : ∀ Y R, Y ⊆ W → R ⊆ W → price c Y ≤ 13 * q → price c R ≤ 13 * q →
      Disjoint (F Y) R → F Y ⊆ F R)
    (hZ : ∀ Z, Z ⊆ W → Z ⊆ nbr Z) (hu : ∀ Z Y, nbr (Z ∪ Y) = nbr Z ∪ nbr Y)
    (hW : ∀ Z, nbr Z ⊆ W)
    (hclose : ∀ S, S ⊆ W → price c S ≤ 13 * q → nbr (F S) ⊆ F S ∪ S)
    (hconn : ∀ S, S ⊆ W → price c S ≤ 13 * q → ∀ Z, Z ⊆ W →
      Disjoint (F S) (nbr Z \ Z) → F S ⊆ Z ∨ Disjoint (F S) Z) :
    ∃ R ⊆ W, price c R ≤ 12 * q ∧ ∀ x ∈ F R, 3 / 4 ≤ ∑ i, if x ∈ F (Q i) then w i else 0 :=
  roundCuts W c q F (reachCost nbr W c) w Q hc hq hw hw1 hQ hF hnest
    (reachCost_zero hc hW) (reachCost_mono nbr W c) (reachCost_submodular hc hZ hu)
    (reachCost_sep hW hF hnest hconn) (reachCost_cut hc hF hclose)

end Hierarchy
