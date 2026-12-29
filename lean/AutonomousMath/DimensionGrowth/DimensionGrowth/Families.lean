import DimensionGrowth.Space

/-! Equivalence between bounded monochromatic components and covers by
disjoint families. Disjointness here means strict pointwise separation. -/

namespace DimensionGrowth

universe u v
variable {X : Type u} [MetricSpace X] {I : Type v} {r D : ℝ}

def Families (X : Type u) [MetricSpace X] (I : Type v) (r D : ℝ) : Prop :=
  ∃ F : I → Set (Set X),
    (∀ x, ∃ i, ∃ A ∈ F i, x ∈ A) ∧
    (∀ i, ∀ A ∈ F i, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) ∧
    ∀ i, ∀ A ∈ F i, ∀ B ∈ F i, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, r < dist x y

private abbrev Chain (r : ℝ) (c : X → I) :=
  Relation.ReflTransGen (fun x y => dist x y ≤ r ∧ c x = c y)

private theorem reverse_chain {c : X → I} {x y : X} (h : Chain r c x y) :
    Chain r c y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact Relation.ReflTransGen.head ⟨by rw [dist_comm]; exact e.1,e.2.symm⟩ ih

private theorem same_color {c : X → I} {x y : X} (h : Chain r c x y) :
    c x = c y := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans e.2

theorem families_iff :
    Families X I r D ↔ ∃ c : X → I, BoundedColoring r D c := by
  constructor
  · rintro ⟨F,cover,mesh,sep⟩
    choose c A mem contains using cover
    refine ⟨c,?_⟩
    intro x y h
    have eq : A x = A y := by
      induction h with
      | refl => rfl
      | @tail u v _ e ih =>
        apply ih.trans
        by_contra ne
        exact (sep (c u) (A u) (mem u) (A v) (by rw [e.2]; exact mem v)
          ne u (contains u) v (contains v)).not_ge e.1
    exact mesh _ _ (mem x) x (contains x) y (by rw [eq]; exact contains y)
  · rintro ⟨c,bound⟩
    let F (i : I) : Set (Set X) := {A | ∃ x, c x = i ∧ A = {y | Chain r c x y}}
    refine ⟨F,fun x => ⟨c x,_,⟨x,rfl,rfl⟩,Relation.ReflTransGen.refl⟩,?_,?_⟩
    · rintro i _ ⟨x,_,rfl⟩ a ha b hb
      exact bound a b ((reverse_chain ha).trans hb)
    · rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne a ha b hb
      by_contra! le
      have col : c a = c b := (same_color ha).symm.trans
        ((hx.trans hy.symm).trans (same_color hb))
      have xy : Chain r c x y := (Relation.ReflTransGen.tail ha ⟨le,col⟩).trans (reverse_chain hb)
      apply ne
      ext z
      exact ⟨fun h => (reverse_chain xy).trans h,fun h => xy.trans h⟩

end DimensionGrowth
