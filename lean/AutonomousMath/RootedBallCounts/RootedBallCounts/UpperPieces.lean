import RootedBallCounts.UpperEncoding
import Mathlib.Data.Fintype.BigOperators

/-!
Cut-edge coding. A dictionary entry is an induced chart numbered in the
ambient set V, with isolated unused positions. Each nonempty piece has one
chart and one marked vertex in it. Only edges crossing pieces are recorded.
-/
namespace RootedBallCounts.Pieces
open Finset
noncomputable section
open scoped Classical

variable {V D I : Type*} {E : V → V → Prop} {K : D → V → V → Prop}

def Inside (E : V → V → Prop) (p : V → I) (x y : V) := E x y ∧ p x = p y

/-- Partition hypotheses from a connected small-diameter decomposition.
The chart includes the whole piece. It need not contain external neighbors. -/
structure View (E : V → V → Prop) (K : D → V → V → Prop) (I : Type*) where
  part : V → I
  name : I → D
  number : I → V ≃ V
  connected : ∀ x y, part x = part y → Relation.ReflTransGen (Inside E part) x y
  induced : ∀ x y, part x = part y →
    E x y → K (name (part x)) (number (part x) x) (number (part x) y)
  sound : ∀ i x y, K (name i) (number i x) (number i y) → E x y

structure Message (I D V : Type*) where
  header : I → Option (D × V)
  deleted : Finset (I × V × V)
  joined : Finset ((I × V) × (I × V))

namespace Message
variable (K : D → V → V → Prop) (m : Message I D V)

def step (i : I) (a b : V) : Prop :=
  (∃ d z, m.header i = some (d,z) ∧ K d a b) ∧ (i,a,b) ∉ m.deleted

def kept (u : I × V) : Prop :=
  ∃ d z, m.header u.1 = some (d,z) ∧ Relation.ReflTransGen (m.step K u.1) z u.2

def edge (a b : I × V) : Prop :=
  (a.1 = b.1 ∧ m.step K a.1 a.2 b.2) ∨ (a,b) ∈ m.joined

end Message

namespace View
variable (v : View E K I)

def key (x : V) : I × V := (v.part x, v.number (v.part x) x)

theorem injective : Function.Injective v.key := by
  intro x y h
  have eq : v.part x = v.part y := congrArg Prod.fst h
  have val : v.number (v.part x) x = v.number (v.part y) y := congrArg Prod.snd h
  rw [eq] at val
  exact (v.number _).injective val

def label (i : I) : Option (D × V) :=
  if h : ∃ x, v.part x = i then some (v.name i, v.number i h.choose) else none

def localPair (p : V × V) : I × V × V :=
  (v.part p.1, v.number (v.part p.1) p.1, v.number (v.part p.1) p.2)

def globalPair (p : V × V) := (v.key p.1, v.key p.2)

variable [Fintype V]

def crossing : Finset (V × V) := univ.filter fun p =>
  E p.1 p.2 ∧ v.part p.1 ≠ v.part p.2

def code : Message I D V := ⟨v.label, v.crossing.image v.localPair, v.crossing.image v.globalPair⟩

theorem deleted_iff (x y : V) : (v.part x, v.number (v.part x) x, v.number (v.part x) y)
    ∈ v.code.deleted ↔ E x y ∧ v.part x ≠ v.part y := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hm, he⟩ := mem_image.mp h
    change (v.part a, v.number (v.part a) a, v.number (v.part a) b) = _ at he
    obtain ⟨hi,hx,hy⟩ := (show v.part a = v.part x ∧
        v.number (v.part a) a = v.number (v.part x) x ∧
        v.number (v.part a) b = v.number (v.part x) y from by simpa using he)
    rw [hi] at hx hy
    have ax := (v.number _).injective hx
    have by' := (v.number _).injective hy
    subst a
    subst b
    exact (mem_filter.mp hm).2
  · intro h
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem joined_iff (x y : V) : (v.key x, v.key y) ∈ v.code.joined ↔
    E x y ∧ v.part x ≠ v.part y := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hm, he⟩ := mem_image.mp h
    have ha : a = x := v.injective (congrArg Prod.fst he)
    have hb : b = y := v.injective (congrArg Prod.snd he)
    subst a
    subst b
    exact (mem_filter.mp hm).2
  · intro h
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem step_iff (x y : V) : v.code.step K (v.part x)
    (v.number (v.part x) x) (v.number (v.part x) y) ↔ Inside E v.part x y := by
  have ex : ∃ z, v.part z = v.part x := ⟨x,rfl⟩
  have lab : v.code.header (v.part x) =
      some (v.name (v.part x), v.number (v.part x) ex.choose) := dite_eq_left ex
  rw [Message.step, v.deleted_iff]
  constructor
  · rintro ⟨⟨d,z,h,e⟩, ok⟩
    have hd : v.name (v.part x) = d := congrArg Prod.fst (Option.some.inj (lab.symm.trans h))
    rw [← hd] at e
    have adj := v.sound _ _ _ e
    exact ⟨adj, Classical.byContradiction fun ne => ok ⟨adj, ne⟩⟩
  · rintro ⟨e,eq⟩
    exact ⟨⟨_,_,lab,v.induced x y eq e⟩,fun h => h.2 eq⟩

theorem edge_iff (x y : V) : v.code.edge K (v.key x) (v.key y) ↔ E x y := by
  rw [Message.edge, v.joined_iff]
  by_cases h : v.part x = v.part y
  · change (v.part x = v.part y ∧ v.code.step K (v.part x)
      (v.number (v.part x) x) (v.number (v.part y) y)) ∨ _ ↔ _
    rw [← h, v.step_iff]
    simp [Inside,h]
  · change (v.part x = v.part y ∧ _) ∨ _ ↔ _
    simp [h]

end View
end
end RootedBallCounts.Pieces
