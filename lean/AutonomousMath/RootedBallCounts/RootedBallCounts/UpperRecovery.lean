import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Defs

/-!
Recovery from chart data and incidences, without assuming that a part is connected.
A position in a numbered chart includes the chart index. A link points from the
owner's position to the same vertex in a neighboring chart.
-/
namespace RootedBallCounts

variable {V C I : Type*}

/-- The decoder has only the numbered charts and links. -/
structure ChartCode (C I : Type*) where
  index : C → I
  edge : C → C → Prop
  link : C → C → Prop

namespace ChartCode

variable (d : ChartCode C I)

def exterior (c : C) : Prop := ∃ a, d.link a c

/-- Flood from the inside endpoints, refusing to enter a deleted position. -/
inductive keep : C → Prop
  | seed {a b} : d.link a b → keep a
  | step {a b} : keep a → d.edge a b → ¬d.exterior b → keep b

def adjacent (a b : C) : Prop := ∃ c, (a = c ∨ d.link a c) ∧ d.edge c b

/-- Witnesses used only by the encoder. Part labels are the chart indices of
the designated positions. Each chart contains its part and its neighbors. -/
structure Realization (E : V → V → Prop) where
  read : C → V
  own : V → C
  read_own : ∀ x, read (own x) = x
  unique : ∀ a b, d.index a = d.index b → read a = read b → a = b
  induced : ∀ a b, d.edge a b ↔ d.index a = d.index b ∧ E (read a) (read b)
  covers : ∀ x y, E x y → ∃ c, d.index c = d.index (own y) ∧ read c = x
  links : ∀ a c, d.link a c ↔ a = own (read c) ∧ d.index a ≠ d.index c ∧
    ∃ y, d.index (own y) = d.index c ∧ E (read c) y

namespace Realization
variable {d} {E : V → V → Prop} (r : d.Realization E)

theorem sound (symm : ∀ {x y}, E x y → E y x) {c} (h : d.keep c) :
    c = r.own (r.read c) := by
  induction h with
  | @seed a b link =>
    have eq := ((r.links a b).mp link).1
    rw [eq, r.read_own]
  | @step a b _ edge live ih =>
    obtain ⟨idx, e⟩ := (r.induced a b).mp edge
    by_cases h : d.index (r.own (r.read b)) = d.index b
    · exact r.unique _ _ h.symm (r.read_own _).symm
    · exact (live ⟨_, (r.links _ b).mpr
        ⟨rfl, h, r.read a, (congrArg d.index ih.symm).trans idx, symm e⟩⟩).elim

/-- The one-part case is sent as a single chart. In all other cases a path
to any vertex outside the part leads to a recorded inside endpoint. -/
theorem complete (symm : ∀ {x y}, E x y → E y x)
    (conn : ∀ x y, Relation.ReflTransGen E x y)
    (proper : ∀ x, ∃ y, d.index (r.own x) ≠ d.index (r.own y))
    (x : V) : d.keep (r.own x) := by
  obtain ⟨y, ne⟩ := proper x
  have path := conn x y
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact (ne rfl).elim
  | @head x z e _ ih =>
    by_cases h : d.index (r.own x) = d.index (r.own z)
    · apply keep.step (ih (fun eq => ne (h.trans eq)))
      · apply (r.induced _ _).mpr
        rw [r.read_own, r.read_own]
        exact ⟨h.symm, symm e⟩
      · rintro ⟨a, link⟩
        obtain ⟨eq, diff, _⟩ := (r.links a _).mp link
        rw [r.read_own] at eq
        exact diff (congrArg d.index eq)
    · obtain ⟨c, idx, val⟩ := r.covers x z e
      apply keep.seed (b := c)
      apply (r.links _ _).mpr
      rw [val]
      exact ⟨rfl, fun eq => h (eq.trans idx), z, idx.symm, e⟩

theorem recover_edge (x y : V) : d.adjacent (r.own x) (r.own y) ↔ E x y := by
  constructor
  · rintro ⟨c, h, edge⟩
    have hx : r.read c = x := by
      rcases h with eq | link
      · rw [← eq, r.read_own]
      · have eq := congrArg r.read ((r.links _ _).mp link).1
        rw [r.read_own, r.read_own] at eq
        exact eq.symm
    have e := ((r.induced _ _).mp edge).2
    rwa [hx, r.read_own] at e
  · intro e
    obtain ⟨c, idx, val⟩ := r.covers _ _ e
    refine ⟨c, ?_, (r.induced _ _).mpr ⟨idx, by rwa [val, r.read_own]⟩⟩
    by_cases h : d.index (r.own x) = d.index c
    · exact Or.inl (r.unique _ _ h ((r.read_own _).trans val.symm))
    · right
      apply (r.links _ _).mpr
      rw [val]
      exact ⟨rfl, h, y, idx.symm, e⟩

theorem recovery (symm : ∀ {x y}, E x y → E y x)
    (conn : ∀ x y, Relation.ReflTransGen E x y)
    (proper : ∀ x, ∃ y, d.index (r.own x) ≠ d.index (r.own y)) :
    ∃ f : V ≃ {c // d.keep c}, ∀ x y, d.adjacent (f x).val (f y).val ↔ E x y := by
  exact ⟨⟨fun x => ⟨r.own x, r.complete symm conn proper x⟩,
    fun c => r.read c.val, r.read_own,
    fun c => Subtype.ext (r.sound symm c.property).symm⟩, r.recover_edge⟩

end Realization
end ChartCode
end RootedBallCounts
