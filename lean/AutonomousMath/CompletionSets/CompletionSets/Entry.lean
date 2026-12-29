import CompletionSets.EntryLower

/-! # Sharp endpoints for connected observations -/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical
open Finset

variable {X : Type*}

variable {P : Spec X} {B : Data P} {d e : Table X} {x y : X} {t : ℝ}

/-- Lower bounds on the distance from x to y given by oriented readings.
Both orientations occur because the observation relation is symmetric. -/
def floorBounds (B : Data P) (x y : X) : Set ℝ :=
  {r | r = 0 ∨ ∃ a b, a ≠ b ∧ P.E a b ∧ r = B.L a b - ceiling B a x - ceiling B y b}

def floorPrice (B : Data P) (x y : X) := sSup (floorBounds B x y)

theorem floor_bound (h : Connected B) (f : Satisfies P B e) (x y : X) :
    ∀ r ∈ floorBounds B x y, r ≤ e x y := by
  rintro r (rfl|⟨a,b,ne,obs,rfl⟩)
  · exact f.1.nn _ _
  linarith only [(f.2 a b ne obs).1,below h f a x,below h f y b,f.1.tri a x b,f.1.tri x y b]

theorem floor_le (h : Connected B) (f : Satisfies P B e) (x y : X) :
    floorPrice B x y ≤ e x y :=
  csSup_le ⟨0,.inl rfl⟩ (floor_bound h f x y)

theorem floor_nonneg (h : Connected B) (f : Satisfies P B e) (x y : X) :
    0 ≤ floorPrice B x y :=
  le_csSup (show BddAbove (floorBounds B x y) from ⟨e x y,fun _ => floor_bound h f x y _⟩)
    (.inl rfl)

theorem edge_floor (h : Connected B) (f : Satisfies P B e) (x y : X)
    {a b : X} (ne : a ≠ b) (obs : P.E a b) :
    B.L a b - ceiling B a x - ceiling B y b ≤ floorPrice B x y :=
  le_csSup (show BddAbove (floorBounds B x y) from ⟨e x y,fun _ => floor_bound h f x y _⟩)
    (.inr ⟨a,b,ne,obs,rfl⟩)

theorem reading_iff (h : Connected B) (f : Satisfies P B e) (d : Table X) :
    Satisfies P B d ↔ Fits (floorPrice B) (ceiling B) d := by
  refine ⟨fun g => ⟨g.1,fun i j => ⟨floor_le h g i j,below h g i j⟩⟩,?_⟩
  have top := ceiling_fit h f
  intro g
  refine ⟨g.1,fun i j ne obs => ⟨?_,(g.2 i j).2.trans (top.2 i j ne obs).2⟩⟩
  have l := edge_floor h f i j ne obs
  rw [top.1.diag,top.1.diag,sub_zero,sub_zero] at l
  exact l.trans (g.2 i j).1

theorem lower_satisfies (h : Connected B) (f : Satisfies P B e) (pos : 0 < t)
    (lo : floorPrice B x y ≤ t) : Satisfies P B (lowered (ceiling B) x y t) := by
  have top := ceiling_fit h f
  refine ⟨lowered_strict top.1 _ _ pos,fun a b ne obs => ?_⟩
  obtain ⟨low,high⟩ := top.2 a b ne obs
  refine ⟨le_min low (le_min ?_ ?_),(lowered_le _ _ _ _ _ _).trans high⟩
  · linarith only [edge_floor h f x y ne obs,lo]
  have rev := edge_floor h f x y (Ne.symm ne) (P.es _ _ obs)
  rw [B.ls b a,top.1.symm b x,top.1.symm y a] at rev
  linarith only [rev,lo]

/-- Every positive value in the interval is attained by a strict completion. -/
theorem prescribe (h : Connected B) (f : Satisfies P B e) (pos : 0 < t)
    (lo : floorPrice B x y ≤ t) (hi : t ≤ ceiling B x y) :
    ∃ q, Satisfies P B q ∧ q x y = t :=
  ⟨_,lower_satisfies h f pos lo,lowered_eq (ceiling_fit h f).1 hi⟩

theorem sharp_readings (h : Connected B) (f : Satisfies P B e) :
    Sharp (floorPrice B) (ceiling B) ∧
      ∀ d, Satisfies P B d ↔ Fits (floorPrice B) (ceiling B) d := by
  have top := (reading_iff h f _).mp (ceiling_fit h f)
  refine ⟨⟨top,?_⟩,reading_iff h f⟩
  intro i j b low
  by_contra! lt
  obtain ⟨t,l,r⟩ := exists_between lt
  have pos := (floor_nonneg h f i j).trans_lt l
  obtain ⟨q,g,eq⟩ := prescribe h f pos l.le (r.le.trans (low _ top))
  exact r.not_ge ((low _ ((reading_iff h f q).mp g)).trans_eq eq)

end
end CompletionSets.Pattern
