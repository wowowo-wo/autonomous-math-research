import MergeRanks.Basic

/-!
# Components of an induced graph

The map f chooses a label for each connected component. The defining
condition says that every subset cutting a color in two must cut an edge.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S W T : Finset V}
  {f g : V → V} {x y : V} {u : ℕ}

omit [DecidableEq V] in
theorem Stable.restrict (h : Stable G W g) (e : S ⊆ W) : Stable G S g :=
  fun i hi j hj => h i (e hi) j (e hj)

structure Blocks (G : V → V → Prop) (W : Finset V) (f : V → V) : Prop where
  stable : Stable G W f
  cross : ∀ S ⊆ W, ∀ x ∈ S, ∀ y ∈ W, y ∉ S → f x = f y →
    ∃ i ∈ S, ∃ j ∈ W, j ∉ S ∧ G i j

/-- Different colors for two vertices can be assigned exactly when
some stable coloring separates them. -/
theorem block_map (hG : Symmetric G) (W : Finset V) : ∃ f, Blocks G W f := by
  classical
  let rel (x y : V) := ∀ g : V → V, Stable G W g → g x = g y
  have rr (x : V) : ∃ y, rel x y := ⟨x, fun _ _ => rfl⟩
  let f (x : V) := Classical.choose (rr x)
  have fx (x : V) : rel x (f x) := Classical.choose_spec (rr x)
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy a
    have he : rel x = rel y := by
      funext z
      apply propext
      exact ⟨fun e g hg => (hg x hx y hy a).symm.trans (e g hg),
        fun e g hg => (hg x hx y hy a).trans (e g hg)⟩
    have aux (p q : V → Prop) (a : ∃ z, p z) (b : ∃ z, q z) (e : p = q) :
        Classical.choose a = Classical.choose b := by cases e; rfl
    exact aux _ _ (rr x) (rr y) he
  · intro S ss x hx y hy ny he
    by_contra! no
    let g := fun z => if z ∈ S then x else y
    have hg : Stable G W g := by
      intro i hi j hj a
      unfold g
      split_ifs with p q q
      · rfl
      · exact (no i p j hj q a).elim
      · exact (no j q i hi p (hG a)).elim
      · rfl
    have hxy : g x = g y := (fx x g hg).trans (by rw [he, ← fx y g hg])
    have : x = y := by simpa [g,hx,ny] using hxy
    exact ny (this ▸ hx)

def chunk (W : Finset V) (f : V → V) (C : Finset V) : Finset V :=
  W.filter fun z => f z ∈ C

@[simp] theorem mem_chunk {C : Finset V} : x ∈ chunk W f C ↔ x ∈ W ∧ f x ∈ C :=
  mem_filter

theorem chunk_sub (W : Finset V) (f : V → V) (C : Finset V) : chunk W f C ⊆ W :=
  filter_subset _ _

theorem chunk_image {C : Finset V} (h : C ⊆ W.image f) : (chunk W f C).image f = C := by
  ext x
  constructor
  · rintro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_chunk.mp hz).2
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (h hx)
    exact mem_image.mpr ⟨z,mem_chunk.mpr ⟨hz,hx⟩,rfl⟩

theorem Blocks.chunk (h : Blocks G W f) (C : Finset V) :
    Blocks G (MergeRanks.chunk W f C) f := by
  refine ⟨h.stable.restrict (chunk_sub _ _ _), ?_⟩
  intro S ss x hx y hy ny he
  obtain ⟨i,hi,j,hj,nj,e⟩ := h.cross S (ss.trans (chunk_sub _ _ _)) x hx y
    (mem_chunk.mp hy).1 ny he
  obtain ⟨hiW, hiC⟩ := mem_chunk.mp (ss hi)
  exact ⟨i,hi,j,mem_chunk.mpr ⟨hj,h.stable i hiW j hj e ▸ hiC⟩,nj,e⟩

def RefinesOn (S : Finset V) (f g : V → V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, f i = f j → g i = g j

theorem Blocks.refines (h : Blocks G W f) (hg : Stable G W g) : RefinesOn W f g := by
  intro x hx y hy he
  by_contra no
  let S := W.filter (fun z => g z = g x)
  obtain ⟨i,hi,j,hj,nj,e⟩ := h.cross S (filter_subset _ _) x (mem_filter.mpr ⟨hx,rfl⟩)
    y hy (fun p => no (mem_filter.mp p).2.symm) he
  obtain ⟨hiW,hix⟩ := mem_filter.mp hi
  exact nj (mem_filter.mpr ⟨hj,(hg i hiW j hj e).symm.trans hix⟩)

theorem RefinesOn.card_le (e : RefinesOn S f g) : (S.image g).card ≤ (S.image f).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    have h := ih (fun i hi j hj => e i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    rw [image_insert, image_insert]
    by_cases a : f x ∈ S.image f
    · obtain ⟨i,hi,he⟩ := mem_image.mp a
      have b : g x ∈ S.image g :=
        mem_image.mpr ⟨i,hi,e i (mem_insert_of_mem hi) x (mem_insert_self _ _) he⟩
      rwa [insert_eq_of_mem a, insert_eq_of_mem b]
    · rw [card_insert_of_notMem a]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ h)

theorem Blocks.few (h : Blocks G W f) (hc : (W.image f).card ≤ u) : Few G W u :=
  fun _ hg => (h.refines hg).card_le.trans hc

end MergeRanks
