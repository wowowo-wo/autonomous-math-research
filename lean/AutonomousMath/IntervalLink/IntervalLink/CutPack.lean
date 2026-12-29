import IntervalLink.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Counting separated points across scales

Extend a maximum coarse packing to a maximal fine packing. A selected point
either uses a new fine center or lies close to an old one. In the latter case
a witness in a controlled distance range uses a new center. Each of these two
assignments is injective. The differences of packing numbers telescope.
-/

noncomputable section

namespace IntervalLink.Cut

open Finset
open scoped Classical

variable {V : Type*} {S A : Finset V} {d : V → V → ℝ} {r R : ℝ}

def Separated (d : V → V → ℝ) (r : ℝ) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < d x y

private theorem extend_pack [DecidableEq V] (hd : Metric d)
    (hr : 0 ≤ r) (hA : A ⊆ S) (hs : Separated d r A) :
    ∃ B : Finset V, A ⊆ B ∧ B ⊆ S ∧ Separated d r B ∧
      (∀ C, A ⊆ C → C ⊆ S → Separated d r C → C.card ≤ B.card) ∧
      ∀ x ∈ S, ∃ y ∈ B, d x y ≤ r := by
  let P := S.powerset.filter (fun C => A ⊆ C ∧ Separated d r C)
  have mem (C : Finset V) : C ∈ P ↔ C ⊆ S ∧ A ⊆ C ∧ Separated d r C := by
    simp only [P, mem_filter, mem_powerset]
  obtain ⟨B, hB, hmax⟩ := P.exists_max_image card ⟨A, (mem A).mpr ⟨hA, Subset.rfl, hs⟩⟩
  obtain ⟨hb, hab, hsep⟩ := (mem B).mp hB
  refine ⟨B, hab, hb, hsep, fun C hac hc hs' => hmax C ((mem C).mpr ⟨hc, hac, hs'⟩), ?_⟩
  intro x hx
  by_contra! hmiss
  have hnot : x ∉ B := by
    intro hx'
    have := hmiss x hx'
    rw [hd.refl] at this
    exact this.not_ge hr
  have hint : Separated d r (insert x B) := by
    intro a ha b hb' hne
    rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb' with rfl | hb'
    · exact (hne rfl).elim
    · exact hmiss _ hb'
    · rw [hd.symm]
      exact hmiss _ ha1
    · exact hsep _ ha1 _ hb' hne
  have h := hmax (insert x B) ((mem _).mpr
    ⟨insert_subset hx hb, hab.trans (subset_insert _ _), hint⟩)
  rw [card_insert_of_notMem hnot] at h
  omega

def capacity (d : V → V → ℝ) (S : Finset V) (r : ℝ) : ℕ :=
  (S.powerset.filter (Separated d r)).sup card

theorem le_capacity (ha : A ⊆ S) (hs : Separated d r A) :
    A.card ≤ capacity d S r :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr ha, hs⟩)

theorem capacity_le (d : V → V → ℝ) (S : Finset V) (r : ℝ) :
    capacity d S r ≤ S.card := by
  apply Finset.sup_le
  intro A hA
  exact card_le_card (mem_powerset.mp (mem_filter.mp hA).1)

theorem antitone_capacity (d : V → V → ℝ) (S : Finset V) (h : r ≤ R) :
    capacity d S R ≤ capacity d S r := by
  apply Finset.sup_le
  intro A hA
  obtain ⟨ha, hs⟩ := mem_filter.mp hA
  exact le_capacity (mem_powerset.mp ha) (fun x hx y hy ne => h.trans_lt (hs x hx y hy ne))

/-- The selected points have mutual distances greater than `r`. Each has a
witness at distance greater than `r` and at most `R`. -/
theorem pack_bound [DecidableEq V] (hd : Metric d) (hr : 0 < r) (hR : r ≤ R)
    (ha : A ⊆ S) (hs : Separated d r A)
    (hw : ∀ x ∈ A, ∃ y ∈ S, r < d x y ∧ d x y ≤ R) :
    A.card ≤ 2 * (capacity d S (r / 3) - capacity d S (2 * R + 4 * r / 3)) := by
  obtain ⟨B, _, hb, hsep, hmax, _⟩ := extend_pack (S := S) (A := ∅) hd
    (show 0 ≤ 2 * R + 4 * r / 3 by linarith) (empty_subset _) (by simp [Separated])
  have hcb : capacity d S (2 * R + 4 * r / 3) ≤ B.card := by
    apply Finset.sup_le
    intro C hC
    obtain ⟨hc, hs'⟩ := mem_filter.mp hC
    exact hmax C (empty_subset C) (mem_powerset.mp hc) hs'
  obtain ⟨F, hbf, hf, hsf, _, hcover⟩ := extend_pack hd (show 0 ≤ r / 3 by linarith) hb
    (fun x hx y hy hne => by linarith [hsep x hx y hy hne])
  have hcf := le_capacity hf hsf
  have choose_center (x : V) : ∃ y, x ∈ S → y ∈ F ∧ d x y ≤ r / 3 := by
    by_cases hx : x ∈ S
    · obtain ⟨y, hy⟩ := hcover x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose f hnear using choose_center
  have choose_witness (x : V) : ∃ y, x ∈ A → y ∈ S ∧ r < d x y ∧ d x y ≤ R := by
    by_cases hx : x ∈ A
    · obtain ⟨y, hy⟩ := hw x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose g hg using choose_witness
  have hinj {x y : V} (hx : x ∈ A) (hy : y ∈ A) (eq : f x = f y) : x = y := by
    by_contra hne
    have hx' := (hnear x (ha hx)).2
    rw [eq] at hx'
    linarith [hs x hx y hy hne, (hnear y (ha hy)).2, hd.tri x (f y) y, hd.symm y (f y)]
  have hdist (x : V) (hx : x ∈ A) :
      f x ≠ f (g x) ∧ d (f x) (f (g x)) ≤ R + 2 * r / 3 := by
    obtain ⟨hy, hlo, hhi⟩ := hg x hx
    have hm := (hnear x (ha hx)).2
    have hw' := (hnear _ hy).2
    constructor
    · intro he
      rw [he] at hm
      linarith [hd.tri x (f (g x)) (g x), hd.symm (g x) (f (g x))]
    · linarith [hd.tri (f x) x (f (g x)), hd.symm (f x) x, hd.tri x (g x) (f (g x))]
  have hnew : (A.filter (fun x => f x ∉ B)).card ≤ (F \ B).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hx, hn⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨(hnear _ (ha hx)).1, hn⟩
    · intro x hx y hy
      exact hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hold : (A.filter (fun x => f x ∈ B)).card ≤ (F \ B).card := by
    apply card_le_card_of_injOn (fun x => f (g x))
    · intro x hx
      obtain ⟨hx, hb'⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨(hnear _ (hg x hx).1).1, ?_⟩
      intro hc
      obtain ⟨hne, hle⟩ := hdist x hx
      linarith [hsep _ hb' _ hc hne]
    · intro x hx y hy heq
      obtain ⟨hx, hbx⟩ := mem_filter.mp hx
      obtain ⟨hy, hby⟩ := mem_filter.mp hy
      apply hinj hx hy
      by_contra hne
      have h := (hdist x hx).2
      change f (g x) = f (g y) at heq
      rw [heq] at h
      linarith [hsep _ hbx _ hby hne, (hdist y hy).2, hd.tri (f x) (f (g y)) (f y),
        hd.symm (f y) (f (g y))]
  have hsum := card_filter_add_card_filter_not (s := A) (fun x => f x ∈ B)
  rw [card_sdiff_of_subset hbf] at hold hnew
  omega

end IntervalLink.Cut
