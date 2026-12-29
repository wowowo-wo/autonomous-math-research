import TripleReports.Step

/-!
# Five successive comparisons

Suppose an edge disappears after five steps. The edges lost between the
first and second steps form a matching. Each endpoint of the original edge
can therefore account for at most one more vertex of its component.
-/

namespace TripleReports

variable {V : Type} {A B C D E F : SimpleGraph V} {x y u v z w : V}

/-- If `xy` is missing after three steps, any other neighbor `u` of `x`
forces `yu` to appear after one step and disappear after two. -/
private theorem three (ab : Step A B) (cd : Step C D) (ac : A ≤ C) (bd : B ≤ D)
    (h : A.Adj x y) (miss : ¬ D.Adj x y) (hu : A.Adj x u) (ne : u ≠ y) :
    B.Adj x u ∧ B.Adj y u ∧ ¬ C.Adj y u := by
  obtain ⟨xu, yu⟩ := ab.forced h (fun e => miss (bd e)) hu ne.symm
  exact ⟨xu, yu, fun e => miss (cd.triangle (ac h) (ac hu) e)⟩

/-- An endpoint of such an edge has at most one other neighbor. -/
private theorem unique_neighbor (ab : Step A B) (bc : Step B C) (cd : Step C D)
    (ac : A ≤ C) (bd : B ≤ D) (h : A.Adj x y) (miss : ¬ D.Adj x y)
    (hu : A.Adj x u) (nu : u ≠ y) (hv : A.Adj x v) (nv : v ≠ y) : u = v := by
  obtain ⟨_, yu, lu⟩ := three ab cd ac bd h miss hu nu
  obtain ⟨_, yv, lv⟩ := three ab cd ac bd h miss hv nv
  exact bc.matching yu lu yv lv

/-- Constraints on paths starting from the edge `yx` in the initial graph.
At the end of a path `yxuz`, the only possible next vertices are `x,y,u`. -/
private structure Restrictions (A B C : SimpleGraph V) (x y : V) : Prop where
  first : ∀ ⦃u⦄, A.Adj x u → u ≠ y → B.Adj y u ∧ ¬ C.Adj y u
  second : ∀ ⦃u z⦄, A.Adj x u → u ≠ y → A.Adj u z → z ≠ x → z ≠ y →
    (B.Adj x z ∧ ¬ C.Adj x z) ∧ (∀ ⦃w⦄, A.Adj z w → w ≠ x → w ≠ y → w = u)

private theorem restrictions (ab : Step A B) (bc : Step B C) (cd : Step C D)
    (de : Step D E) (ef : Step E F) (ac : A ≤ C) (bd : B ≤ D) (ce : C ≤ E) (df : D ≤ F)
    (h : A.Adj x y) (miss : ¬ F.Adj x y) : Restrictions A B C x y := by
  have missD : ¬ D.Adj x y := fun e => miss (df e)
  refine ⟨fun _ hu ne => (three ab cd ac bd h missD hu ne).2, ?_⟩
  intro u z hu nu uz zx zy
  obtain ⟨xu, yu, _⟩ := three ab cd ac bd h missD hu nu
  have missE : ¬ E.Adj u y :=
    fun e => miss (ef.triangle (ce (ac h)) (ce (ac hu)) e.symm)
  have only : ∀ ⦃t⦄, B.Adj u t → t ≠ y → t = x :=
    fun _ e ne => unique_neighbor bc cd de bd ce yu.symm missE e ne xu.symm h.ne
  have lost : ¬ B.Adj u z := fun e => zx (only e zy)
  have xz := (ab.forced uz lost hu.symm zx).2.symm
  refine ⟨⟨xz, ?_⟩, ?_⟩
  · intro e
    have zu := unique_neighbor cd de ef ce df (ac h) miss e zy (ac hu) nu
    exact uz.ne zu.symm
  · intro w zw wx wy
    by_contra wu
    have uw := (ab.forced uz.symm (fun e => lost e.symm) zw (Ne.symm wu)).2
    exact wx (only uw wy)

/-- Group the possible extra vertices by the endpoint of the lost edge in
the second comparison. A vertex here is reached from `x` in one step or
from `y` in two steps. -/
private def Side (A : SimpleGraph V) (x y z : V) : Prop :=
  (A.Adj x z ∧ z ≠ y) ∨ ∃ u, A.Adj y u ∧ u ≠ x ∧ A.Adj u z ∧ z ≠ y ∧ z ≠ x

private theorem Side.lost (r : Restrictions A B C x y) (s : Restrictions A B C y x)
    (hz : Side A x y z) : B.Adj y z ∧ ¬ C.Adj y z := by
  rcases hz with ⟨e, ne⟩ | ⟨u, hu, nu, uz, zy, zx⟩
  · exact r.first e ne
  · exact (s.second hu nu uz zy zx).1

private theorem Side.next (s : Restrictions A B C y x) (hz : Side A x y z)
    (zw : A.Adj z w) (wx : w ≠ x) (wy : w ≠ y) : Side A y x w := by
  rcases hz with ⟨e, ne⟩ | ⟨u, hu, nu, uz, zy, zx⟩
  · exact .inr ⟨z, e, ne, zw, wx, wy⟩
  · have wu := (s.second hu nu uz zy zx).2 zw wy wx
    exact wu.symm ▸ Or.inl ⟨hu, nu⟩

private theorem representative (bc : Step B C) (r : Restrictions A B C x y)
    (s : Restrictions A B C y x) : ∃ u, ∀ ⦃z⦄, Side A x y z → z = u := by
  by_cases existsSide : ∃ u, Side A x y u
  · obtain ⟨u, hu⟩ := existsSide
    refine ⟨u, ?_⟩
    intro z hz
    obtain ⟨yu, lu⟩ := hu.lost r s
    obtain ⟨yz, lz⟩ := hz.lost r s
    exact bc.matching yz lz yu lu
  · exact ⟨x, fun z hz => (existsSide ⟨z, hz⟩).elim⟩

/-- Five comparisons preserve an edge whenever its original component
contains at least five vertices and the graphs increase every two steps. -/
theorem five {V : Type} [Fintype V] {A B C D E F : SimpleGraph V}
    (ab : Step A B) (bc : Step B C) (cd : Step C D) (de : Step D E) (ef : Step E F)
    (ac : A ≤ C) (bd : B ≤ D) (ce : C ≤ E) (df : D ≤ F) {x y : V}
    (h : A.Adj x y) (big : 5 ≤ Nat.card {v // A.Reachable x v}) : F.Adj x y := by
  by_contra miss
  have r := restrictions ab bc cd de ef ac bd ce df h miss
  have s := restrictions ab bc cd de ef ac bd ce df h.symm (fun e => miss e.symm)
  obtain ⟨u, left⟩ := representative bc r s
  obtain ⟨v, right⟩ := representative bc s r
  apply not_cover_four big x y u v
  intro z hz
  let P := fun w => w = x ∨ w = y ∨ Side A x y w ∨ Side A y x w
  have closed : ∀ ⦃a b⦄, P a → A.Adj a b → P b := by
    intro a b ha e
    by_cases bx : b = x
    · exact .inl bx
    by_cases by' : b = y
    · exact .inr (.inl by')
    refine Or.inr (Or.inr ?_)
    rcases ha with rfl | rfl | ha | ha
    · exact .inl (.inl ⟨e, by'⟩)
    · exact .inr (.inl ⟨e, bx⟩)
    · exact .inr (ha.next s e bx by')
    · exact .inl (ha.next r e by' bx)
  exact (of_reachable (P := P) (.inl rfl) closed hz).imp_right
    (Or.imp_right (Or.imp (left (z := z)) (right (z := z))))

end TripleReports
