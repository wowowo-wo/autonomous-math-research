import MergeRanks.Grow
import MergeRanks.Mass
import MergeRanks.Numbers

/-!
# How many labels can occur in positive extensions?

An edge missing from all positive samples restricts the sizes of
unions of components. Apply this restriction to a sample with two
free places, keeping its smallest component separate.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : V → V → Prop}
  {S W C E T : Finset V} {f g : V → V} {x y z : V} {k u v : ℕ} {U : Finset ℕ}


private theorem edge_limit (h : Blocks G univ g) (e : G x y) (nxy : x ≠ y) (hu : u < k)
    (no : ∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → ¬ Few G S u)
    (cs : C ⊆ univ.image g) (cx : g x ∈ C) (cc : C.card ≤ u) :
    (chunk univ g C).card < k := by
  have eq := h.stable x (mem_univ x) y (mem_univ y) e
  by_contra! ge
  obtain ⟨S,hx,hy,_,hk,hf⟩ := (h.chunk C).pair (mem_chunk.mpr ⟨mem_univ x,cx⟩)
    (mem_chunk.mpr ⟨mem_univ y,eq ▸ cx⟩) nxy e ge
    (by rw [chunk_image cs];exact cc.trans_lt hu)
  rw [chunk_image cs] at hf
  exact no S hk hx hy (hf.mono cc)

private theorem omit_one (h : Blocks G univ g) (e : G x y) (nxy : x ≠ y)
    (hk : 3 ≤ k) (hu : u < k)
    (no : ∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → ¬ Few G S u)
    (cs : C ⊆ univ.image g) (nx : g x ∉ C) (cc : C.card = u) (hz : z ∈ C) :
    (C.erase z).sum (mass univ g) ≤ k-3 := by
  have a := edge_limit h e nxy hu no
    (insert_subset (mem_image_of_mem g (mem_univ x)) ((erase_subset z C).trans cs))
    (mem_insert_self _ _) (by rw [card_insert_of_notMem
      (show g x ∉ C.erase z from fun p => nx (mem_of_mem_erase p)),card_erase_add_one hz,cc])
  rw [chunk_count, sum_insert (by exact fun p => nx (mem_of_mem_erase p))] at a
  have m : 2 ≤ mass univ g (g x) := by
    have hxy := h.stable x (mem_univ _) y (mem_univ _) e
    have sub : ({x,y} : Finset V) ⊆ (univ.filter fun i => g i = g x) := by
      exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp [hxy]))
    simpa [nxy,mass] using card_le_card sub
  change mass univ g (g x) + (C.erase z).sum (mass univ g) < k at a
  omega

theorem extension_bound (hG : Symmetric G) (e : G x y) (nxy : x ≠ y)
    (hk : 3 ≤ k) (hu : u < k) (hu2 : 2 ≤ u)
    (no : ∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → ¬ Few G S u)
    (nt : x ∉ T) (ny : y ∉ T) (tc : T.card = k-2) {B : Finset V}
    (hb : B.Nonempty) (good : ∀ z ∈ B, ∃ S : Finset V, T ⊆ S ∧ z ∈ S ∧ Few G S u) :
    (T ∪ B).card ≤ k - 3 + (k - 3)/(u - 1) := by
  obtain ⟨g,h⟩ := block_map hG univ
  have cg := h.stable x (mem_univ _) y (mem_univ _) e
  let C := T.image g
  have cs : C ⊆ univ.image g := image_mono g (subset_univ _)
  have a : u < (insert (g x) C).card := by
    by_contra! b
    have lim := edge_limit h e nxy hu no
      (insert_subset (mem_image_of_mem g (mem_univ _)) cs) (mem_insert_self _ _) b
    have sub : insert x (insert y T) ⊆ chunk univ g (insert (g x) C) := by
      refine insert_subset (by simp) (insert_subset (by simp [cg]) ?_)
      exact fun i hi => mem_chunk.mpr ⟨mem_univ _,mem_insert_of_mem (mem_image_of_mem g hi)⟩
    have q := card_le_card sub
    rw [card_insert_of_notMem (by simp [nxy,nt]),card_insert_of_notMem ny] at q
    omega
  have cover (z : V) (hz : z ∈ B) : (insert (g z) C).card ≤ u := by
    obtain ⟨S,s,hz',p⟩ := good z hz
    exact (card_le_card (insert_subset (mem_image_of_mem g hz') (image_mono g s))).trans
      (p g (h.stable.restrict (subset_univ _)))
  have c : C.card = u := by
    obtain ⟨z,hz⟩ := hb
    have up := (card_le_card (subset_insert (g z) C)).trans (cover z hz)
    have lo := card_insert_le (g x) C
    omega
  have nx : g x ∉ C := by intro p;rw [insert_eq_of_mem p,c] at a;omega
  have sub : T ∪ B ⊆ chunk univ g C := by
    intro i hi
    refine mem_chunk.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with p|p
    · exact mem_image_of_mem g p
    · by_contra n
      have hh := cover i p
      rw [card_insert_of_notMem n,c] at hh
      omega
  obtain ⟨z,hz,hmin⟩ := exists_min_image C (mass univ g) (card_pos.mp (by omega))
  have lo := omit_one h e nxy hk hu no cs nx c hz
  have mn : (u-1)*mass univ g z ≤ (C.erase z).sum (mass univ g) := by
    have q := sum_le_sum (s:=C.erase z)
      (fun i hi => hmin i (mem_of_mem_erase hi))
    simpa only [sum_const,smul_eq_mul,card_erase_of_mem hz,c] using q
  have lg := small_mass hu2 hk (mn.trans lo)
  apply (card_le_card sub).trans
  rw [chunk_count,← add_sum_erase C (mass univ g) hz,add_comm]
  exact Nat.add_le_add lo lg

end MergeRanks
