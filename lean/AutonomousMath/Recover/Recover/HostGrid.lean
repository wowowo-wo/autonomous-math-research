import Recover.HostScheme
import Recover.ScalePad

/-! # A sparse graph for the grid and its blocks

The symbols encoding a block index use two positions. The auxiliary
centers of each type consist of a single star center and a separate
center for each position and symbol. Connecting centers of opposite
types at unequal symbols gives paths of length two exactly where needed.
-/

namespace Recover.Grid.Gadget
open Network Point Body
open scoped Classical

variable {h f p : ℕ}

abbrev Symbol (p : ℕ) := Fin (Nat.sqrt p + 1)
abbrev Code (p : ℕ) := Fin p ↪ Cell (Nat.sqrt p + 1)
abbrev Port (p : ℕ) := Option (Fin 2 × Symbol p)
abbrev Aux (f p : ℕ) := Fin f × Bool × Port p

theorem has_code (hp : 2 ≤ p) : Nonempty (Code p) := by
  refine Function.Embedding.nonempty_of_card_le ?_
  simpa [Cell, pow_two] using (symbols hp).1

def side : Bool → Fin p → Body p
  | false => vert
  | true => horiz

def fits (α : Code p) (i : Fin p) : Port p → Prop
  | none => True
  | some (t,z) => coord (α i) t = z

def owns (α : Code p) (a : Aux f p) (x : Label h f p) : Prop :=
  ∃ i, x = .inr (a.1, side a.2.1 i) ∧ fits α i a.2.2

def adjacent (α : Code p) (a b : Aux f p) : Prop :=
  a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧
  ∀ i j, fits α i a.2.2 → fits α j b.2.2 → i ≠ j

private theorem same_side (b : Bool) (i j : Fin p) :
    within (side b i) (side b j) ≤ 1 := by
  cases b <;> simp [side, within] <;> split <;> decide

private theorem two_sides (b c : Bool) {i j : Fin p} (ne : i ≠ j) :
    within (side b i) (side c j) ≤ 2 := by
  cases b <;> cases c <;> simp [side, within, ne, ne.symm]

private theorem any_sides (b c : Bool) (i j : Fin p) :
    within (side b i) (side c j) ≤ 3 := by
  cases b <;> cases c <;> simp [side, within] <;> split <;> decide

def scheme (α : Code p) (u : Secret h f p) : Scheme (Aux f p) (Fin f) (d u) where
  group a := a.1
  member := owns α
  near := adjacent α
  symm a b ab :=
    ⟨ab.1.symm, ab.2.1.symm, fun _ _ hi hj => (ab.2.2 _ _ hj hi).symm⟩
  common _ _ ab := ab.1
  one := by
    rintro a _ _ ⟨i, rfl, _⟩ ⟨j, rfl, _⟩
    simp only [d, raw, blocks, ↓reduceIte]
    exact_mod_cast same_side a.2.1 i j
  two := by
    rintro a b _ _ ab ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
    simp only [d, raw, blocks, ab.1, ↓reduceIte]
    exact_mod_cast two_sides a.2.1 b.2.1 (ab.2.2 i j hi hj)
  three := by
    rintro a b _ _ ab ⟨i, rfl, _⟩ ⟨j, rfl, _⟩
    change a.1 = b.1 at ab
    simp only [d, raw, blocks, ab, ↓reduceIte]
    exact_mod_cast any_sides a.2.1 b.2.1 i j

/-- Slots for the direct edges, star edges and symbol edges. -/
inductive Edge (h f p : ℕ)
  | centerTo (x : Label h f p)
  | rootCell (x : Cell h)
  | rootMarker (m : Marker h)
  | incidence (x : Cell h) (t : Fin 2)
  | crossing (i j : Fin h)
  | chosen (x : Cell h) (b : Fin f)
  | anchorTo (b : Fin f) (s : Bool) (i : Fin p)
  | star (b : Fin f) (s : Bool) (i : Fin p)
  | port (b : Fin f) (s : Bool) (i : Fin p) (t : Fin 2)
  | link (b : Fin f) (t : Fin 2) (i j : Symbol p)
  deriving Fintype

def layout (α : Code p) (u : Secret h f p) : Edge h f p → Wire (Label h f p) (Aux f p)
  | .centerTo x => .pair (.inl center) x
  | .rootCell x => .pair (.inl root) (.inl (cell x))
  | .rootMarker m => .pair (.inl root) (.inl (marker m))
  | .incidence x t => .pair (.inl (cell x)) (.inl (marker (t, coord x t)))
  | .crossing i j => .pair (.inl (marker (0,i))) (.inl (marker (1,j)))
  | .chosen x b => .pair (.inl (cell x)) (.inr (b, vert (u (x,b))))
  | .anchorTo b s i => .pair (.inr (b,anchor)) (.inr (b,side s i))
  | .star b s i => .spoke (.inr (b,side s i)) (b,s,none)
  | .port b s i t =>
    .spoke (.inr (b,side s i)) (b,s,some (t, coord (α i) t))
  | .link b t i j =>
    if i = j then .pair (.inl center) (.inl center)
    else .bridge (b,false,some (t,i)) (b,true,some (t,j))

theorem valid (α : Code p) (u : Secret h f p) (e : Edge h f p) :
    (scheme α u).legal (layout α u e) := by
  cases e <;> try exact True.intro
  case star b s i => exact ⟨i, rfl, True.intro⟩
  case port b s i t => exact ⟨i, rfl, rfl⟩
  case link b t i j =>
    rw [layout]
    split
    · exact True.intro
    · rename_i ne
      refine ⟨rfl, Bool.false_ne_true, ?_⟩
      intro a c ha hc eq
      subst c
      exact ne (Eq.trans (Eq.symm ha) hc)

/-- Exact count including the unused equal-symbol slots. -/
theorem edge_count (h f p : ℕ) : Fintype.card (Edge h f p) =
    4 * (h*h) + 2*h + Fintype.card (Label h f p) + h*h*f +
      f * (8*p + 2*(Nat.sqrt p + 1)^2) := by
  rw [← Fintype.card_congr (Edge.proxyTypeEquiv h f p)]
  simp [Cell, Marker, Symbol]
  ring

theorem slots (h f : ℕ) (hp : 2 ≤ p) : Fintype.card (Aux f p) ≤ Fintype.card (Edge h f p) := by
  rw [edge_count]
  apply le_add_left
  simp only [Aux, Port, Symbol, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option]
  apply Nat.mul_le_mul_left
  nlinarith

end Recover.Grid.Gadget
