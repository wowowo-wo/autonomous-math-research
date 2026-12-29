import MergeRanks.Basic

/-!
# Counting successful vertex deletions

A sample with at least `u + 2` vertices has at most `u` components exactly
when at least `u + 1` single-vertex deletions have at most `u` components.
For the forward implication, grow the sample from one representative per
component. Adding a vertex along an edge preserves every successful deletion
except possibly the attachment vertex, and gives a new successful deletion.
-/

namespace MergeRanks
open Finset

section
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
  {S T : Finset V} {u : ℕ}

/-- A set closed under taking neighbors in the sample. -/
private def Closed (G : V → V → Prop) (S T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ S, G x y → y ∈ T

/-- Vertices with the same closed sets have a common representative.
These representatives form a stable coloring, and any closed set containing
all of them contains the whole sample. -/
private theorem roots (g : Symmetric G) (hs : S.Nonempty) (h : Few G S u) :
    ∃ R ⊆ S, R.card ≤ u ∧ ∀ T, R ⊆ T → Closed G S T → S ⊆ T := by
  obtain ⟨a, _⟩ := hs
  let : Nonempty V := ⟨a⟩
  let key : V → Finset V → Prop := fun x T => Closed G S T ∧ x ∈ T
  let f : V → V := fun x => Function.invFun key (key x)
  have repr (x : V) : key (f x) = key x := Function.invFun_eq ⟨x, rfl⟩
  have stable : Stable G S f := by
    intro x hx y hy e
    apply congrArg (Function.invFun key)
    funext T
    exact propext ⟨fun ⟨c, hx'⟩ => ⟨c, c x hx' y hy e⟩,
      fun ⟨c, hy'⟩ => ⟨c, c y hy' x hx (g e)⟩⟩
  refine ⟨S.image f, image_subset_iff.mpr ?_, h f stable, ?_⟩
  · intro x hx
    have c : Closed G S S := fun _ _ _ hy _ => hy
    exact ((congrFun (repr x) S).mpr ⟨c, hx⟩).2
  · intro T ht c x hx
    exact ((congrFun (repr x) T).mp ⟨c, ht (mem_image_of_mem f hx)⟩).2

omit [DecidableEq V] in
private theorem restrict {f : V → V} (h : Stable G S f) (ht : T ⊆ S) :
    Stable G T f :=
  fun x hx y hy e => h x (ht hx) y (ht hy) e

private theorem attach {x y : V} (ht : Few G T u) (hy : y ∈ T) (e : G y x) :
    Few G (insert x T) u := by
  intro f hf
  have he := hf y (mem_insert_of_mem hy) x (mem_insert_self _ _) e
  rw [image_insert, ← he, insert_eq_of_mem (mem_image_of_mem f hy)]
  exact ht f (restrict hf (subset_insert _ _))

private def Ready (G : V → V → Prop) (T : Finset V) (u : ℕ) : Prop :=
  Few G T u ∧ (u < T.card →
    ∃ D ⊆ T, u + 1 ≤ D.card ∧ ∀ z ∈ D, Few G (T.erase z) u)

private theorem grow {x y : V} (ht : Ready G T u) (hx : x ∉ T)
    (hy : y ∈ T) (e : G y x) : Ready G (insert x T) u := by
  refine ⟨attach ht.1 hy e, ?_⟩
  intro hlarge
  by_cases hsmall : T.card ≤ u
  · refine ⟨insert x T, Subset.rfl, hlarge, ?_⟩
    intro z hz f _
    refine card_image_le.trans ?_
    rw [card_erase_of_mem hz, card_insert_of_notMem hx, Nat.add_sub_cancel]
    exact hsmall
  obtain ⟨D, hd, n, good⟩ := ht.2 (lt_of_not_ge hsmall)
  have hd' : D.erase y ⊆ T := (erase_subset _ _).trans hd
  refine ⟨insert x (D.erase y), insert_subset_insert x hd', ?_, ?_⟩
  · rw [card_insert_of_notMem (fun h => hx (hd' h))]
    by_cases h : y ∈ D
    · rw [card_erase_of_mem h]
      omega
    · rw [erase_eq_of_notMem h]
      omega
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simpa only [erase_insert hx] using ht.1
    · have hne : x ≠ z := fun h => hx (h ▸ hd' hz)
      rw [erase_insert_of_ne hne]
      obtain ⟨hzy, hzD⟩ := mem_erase.mp hz
      exact attach (good z hzD) (mem_erase.mpr ⟨hzy.symm, hy⟩) e

private theorem many_deletions (g : Symmetric G) (hs : u < S.card) (h : Few G S u) :
    ∃ D ⊆ S, u + 1 ≤ D.card ∧ ∀ z ∈ D, Few G (S.erase z) u := by
  classical
  obtain ⟨R, hr, nr, cover⟩ := roots g (card_pos.mp (by omega)) h
  let family := S.powerset.filter fun T => R ⊆ T ∧ Ready G T u
  have mem (T) : T ∈ family ↔ T ⊆ S ∧ R ⊆ T ∧ Ready G T u := by
    simp only [family, mem_filter, mem_powerset]
  have start : R ∈ family := (mem R).mpr
    ⟨hr, Subset.rfl, fun _ _ => card_image_le.trans nr, fun hl => (not_lt_of_ge nr hl).elim⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image family card ⟨R, start⟩
  obtain ⟨hts, hrt, ready⟩ := (mem T).mp ht
  have closed : Closed G S T := by
    intro y hy x hx e
    by_contra hxt
    have larger := hmax (insert x T) ((mem _).mpr
      ⟨insert_subset hx hts, hrt.trans (subset_insert _ _), grow ready hxt hy e⟩)
    rw [card_insert_of_notMem hxt] at larger
    omega
  have heq := Subset.antisymm hts (cover T hrt closed)
  subst T
  exact ready.2 hs

/-- Every successful deletion must remove a unique color if a stable
coloring uses more than `u` colors. An additional vertex would then
force at least `u + 2` colors, which one deletion cannot repair. -/
private theorem of_many_deletions (hs : u + 2 ≤ S.card)
    (h : ∃ D ⊆ S, u + 1 ≤ D.card ∧ ∀ z ∈ D, Few G (S.erase z) u) :
    Few G S u := by
  obtain ⟨A, ha, na, good⟩ := h
  obtain ⟨D, hd, nd⟩ := exists_subset_card_eq na
  have hds := hd.trans ha
  intro f hf
  have small (z) (hz : z ∈ D) : ((S.erase z).image f).card ≤ u :=
    good z (hd hz) f (restrict hf (erase_subset _ _))
  by_contra hbad
  have unique (z) (hz : z ∈ D) (y) (hy : y ∈ S) (he : f z = f y) : z = y := by
    by_contra hne
    apply hbad
    refine (card_le_card (image_subset_iff.mpr ?_)).trans (small z hz)
    intro w hw
    by_cases hwz : w = z
    · subst w
      rw [he]
      exact mem_image_of_mem f (mem_erase.mpr ⟨Ne.symm hne, hy⟩)
    · exact mem_image_of_mem f (mem_erase.mpr ⟨hwz, hw⟩)
  obtain ⟨x, hx, hxd⟩ := exists_mem_notMem_of_card_lt_card (show D.card < S.card by omega)
  have sub : D.image f ⊂ S.image f := by
    refine (ssubset_iff_of_subset (image_subset_image hds)).mpr
      ⟨f x, mem_image_of_mem f hx, ?_⟩
    intro hm
    obtain ⟨z, hz, he⟩ := mem_image.mp hm
    exact hxd (unique z hz x hx he ▸ hz)
  have hinj : Set.InjOn f (D : Set V) := fun a ha b hb => unique a ha b (hds hb)
  have lower := card_lt_card sub
  rw [card_image_iff.mpr hinj, nd] at lower
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < D.card by omega)
  have upper : (S.image f).card ≤ u + 1 := by
    calc
      _ = (insert (f z) ((S.erase z).image f)).card := by
        rw [← image_insert, insert_erase (hds hz)]
      _ ≤ _ := (card_insert_le _ _).trans (Nat.add_le_add_right (small z hz) 1)
  exact (not_lt_of_ge upper) lower

theorem few_iff_deletions (g : Symmetric G) (hs : u + 2 ≤ S.card) :
    Few G S u ↔ ∃ D ⊆ S, u + 1 ≤ D.card ∧ ∀ z ∈ D, Few G (S.erase z) u :=
  ⟨many_deletions g (by omega), of_many_deletions hs⟩

end

/-- Equal tests on all `k`-samples extend to all samples of size `k+1`. -/
theorem Same.succ {V : Type*} [Fintype V] [DecidableEq V] {G H : V → V → Prop}
    {k : ℕ} {U : Finset ℕ} (e : Same G H k U) (g : Symmetric G) (h : Symmetric H)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) : Same G H (k + 1) U := by
  intro S hs u hU
  have hm : u + 2 ≤ S.card := by have := (hu u hU).2; omega
  rw [few_iff_deletions g hm, few_iff_deletions h hm]
  refine exists_congr fun D => and_congr_right fun hd => and_congr_right fun _ =>
    forall_congr' fun z => forall_congr' fun hz => e _ ?_ u hU
  rw [card_erase_of_mem (hd hz), hs, Nat.add_sub_cancel]

end MergeRanks
