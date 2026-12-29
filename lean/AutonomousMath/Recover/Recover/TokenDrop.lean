import Recover.Predictor

/-! # Tokens discharged by reading pairs and rows -/

namespace Recover
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {B d : Table X} {F : Finset (X × X)}
  {S T : Domain X} {x y : X}

/-- An ordered pair is charged for membership in the certificate, a wrong
prediction in either direction, or a wrong prediction one certificate edge away. -/
def token (B d : Table X) (F : Finset (X × X)) (x y : X) : Prop :=
  (x,y) ∈ F ∨ B x y ≠ d x y ∨ B y x ≠ d y x ∨
    ∃ z, (x,z) ∈ F ∧ B z y ≠ d z y

private def unseen (F : Finset (X × X)) (S : Domain X) :=
  F.filter (fun p => ¬Known S p.1 p.2)

private def incomplete (F : Finset (X × X)) (S : Domain X) :=
  F.filter (fun p => ¬Full S p.1 ∧ ¬Full S p.2)

/-- A certificate pair can contribute twice, once until it is known
and once until at least one endpoint row is determined. -/
def vertex (F : Finset (X × X)) (S : Domain X) : ℝ :=
  ((unseen F S).card : ℝ) + (incomplete F S).card

theorem vertex_nonneg (F : Finset (X × X)) (S : Domain X) : 0 ≤ vertex F S :=
  add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem vertex_le (F : Finset (X × X)) (S : Domain X) : vertex F S ≤ 2 * F.card := by
  rw [two_mul]
  exact add_le_add (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_le.mpr (card_filter_le _ _))

private theorem unseen_mono (F : Finset (X × X)) (sub : T ⊆ S) :
    unseen F T ⊆ unseen F S := by
  intro p hp
  obtain ⟨hF,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hF, fun k => h (k.mono sub)⟩

private theorem incomplete_mono (F : Finset (X × X)) (sub : T ⊆ S) :
    incomplete F T ⊆ incomplete F S := by
  intro p hp
  obtain ⟨hF,hx,hy⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hF, fun k => hx (k.mono sub), fun k => hy (k.mono sub)⟩

theorem vertex_mono (F : Finset (X × X)) (sub : T ⊆ S) :
    vertex F T ≤ vertex F S :=
  add_le_add (Nat.cast_le.mpr (card_le_card (unseen_mono F sub)))
    (Nat.cast_le.mpr (card_le_card (incomplete_mono F sub)))

/-- Every charged row supplies a disappearing pair with that row as its first
coordinate. Projecting onto first coordinates prevents double counting. -/
theorem vertex_drop (sub : T ⊆ S) (ty : Full T y) (sy : ¬ Full S y)
    (G : Finset X)
    (hG : ∀ x ∈ G, (¬Full S x ∧ (x,y) ∈ F) ∨
      ∃ z, (x,z) ∈ F ∧ ¬Known S x z ∧ Known T x z) :
    vertex F T + G.card ≤ vertex F S := by
  let A := unseen F S \ unseen F T
  let C := incomplete F S \ incomplete F T
  have covers : G ⊆ (A ∪ C).image Prod.fst := by
    intro x hx
    rcases hG x hx with ⟨sx,hxy⟩ | ⟨z,hxz,sz,tz⟩
    · refine mem_image.mpr ⟨(x,y), mem_union.mpr (.inr (mem_sdiff.mpr ⟨?_,?_⟩)), rfl⟩
      · exact mem_filter.mpr ⟨hxy,sx,sy⟩
      · exact fun h => (mem_filter.mp h).2.2 ty
    · refine mem_image.mpr ⟨(x,z), mem_union.mpr (.inl (mem_sdiff.mpr ⟨?_,?_⟩)), rfl⟩
      · exact mem_filter.mpr ⟨hxz, sz⟩
      · exact fun h => (mem_filter.mp h).2 tz
  have count := (card_le_card covers).trans (card_image_le.trans (card_union_le A C))
  have au : A.card + (unseen F T).card = (unseen F S).card :=
    card_sdiff_add_card_eq_card (unseen_mono F sub)
  have ci : C.card + (incomplete F T).card = (incomplete F S).card :=
    card_sdiff_add_card_eq_card (incomplete_mono F sub)
  unfold vertex
  exact_mod_cast (show (unseen F T).card + (incomplete F T).card + G.card ≤
    (unseen F S).card + (incomplete F S).card by omega)

variable [Fintype X]

def ordinary (B d : Table X) (F : Finset (X × X)) (S : Domain X) : ℝ :=
  ((univ.filter (fun p : X × X => token B d F p.1 p.2 ∧ ¬Known S p.1 p.2)).card : ℝ)

theorem ordinary_nonneg (B d : Table X) (F : Finset (X × X)) (S : Domain X) :
    0 ≤ ordinary B d F S := Nat.cast_nonneg _

private theorem ordinary_subset (B d : Table X) (F : Finset (X × X)) (sub : T ⊆ S) :
    (univ.filter (fun p : X × X => token B d F p.1 p.2 ∧ ¬Known T p.1 p.2)) ⊆
    (univ.filter (fun p : X × X => token B d F p.1 p.2 ∧ ¬Known S p.1 p.2)) := by
  intro p hp
  obtain ⟨hu,ht,hk⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hu,ht,fun k => hk (k.mono sub)⟩

theorem ordinary_mono (B d : Table X) (F : Finset (X × X)) (sub : T ⊆ S) :
    ordinary B d F T ≤ ordinary B d F S :=
  Nat.cast_le.mpr (card_le_card (ordinary_subset B d F sub))

theorem ordinary_drop (sub : T ⊆ S) (hs : ¬Known S x y) (ht : Known T x y)
    (charge : token B d F x y) :
    ordinary B d F T + 1 ≤ ordinary B d F S := by
  unfold ordinary
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
  apply card_lt_card
  refine ⟨ordinary_subset B d F sub, ?_⟩
  intro back
  exact (mem_filter.mp (back (x := (x,y)) (mem_filter.mpr ⟨mem_univ _,charge,hs⟩))).2.2 ht

end
end Recover
