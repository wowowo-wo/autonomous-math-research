import Recover.Basic
import Mathlib.Tactic.DeriveFintype

/-! # A grid of independent choices in the distance table -/

namespace Recover

abbrev Cell (h : ℕ) := Fin h × Fin h

namespace Grid

abbrev Marker (h : ℕ) := Fin 2 × Fin h
abbrev Secret (h f p : ℕ) := Cell h × Fin f → Fin p

inductive Point (h : ℕ) where
  | center
  | root
  | cell (x : Cell h)
  | marker (m : Marker h)
  deriving DecidableEq, Fintype

inductive Body (p : ℕ) where
  | anchor
  | vert (i : Fin p)
  | horiz (i : Fin p)
  deriving DecidableEq, Fintype

abbrev Label (h f p : ℕ) := Point h ⊕ (Fin f × Body p)

open Point Body

variable {h f p : ℕ}

theorem card_body (p : ℕ) : Fintype.card (Body p) = 2 * p + 1 := by
  rw [← Fintype.card_congr (Body.proxyTypeEquiv p)]
  simp
  omega

theorem card_label (h f p : ℕ) :
    Fintype.card (Label h f p) = h * h + 2 * h + 2 + f * (2 * p + 1) := by
  rw [Fintype.card_sum, ← Fintype.card_congr (Point.proxyTypeEquiv h)]
  simp [Cell, Marker, card_body]
  omega

theorem card_index (h f : ℕ) : Fintype.card (Cell h × Fin f) = h * h * f := by
  simp [Cell]

def coord (x : Cell h) (t : Fin 2) : Fin h := if t = 0 then x.1 else x.2

def base : Point h → Point h → ℕ
  | center, center | root, root => 0
  | center, root | root, center => 2
  | center, cell _ | cell _, center => 3
  | root, cell _ | cell _, root => 1
  | center, marker _ | marker _, center | root, marker _ | marker _, root => 2
  | cell x, cell y => if x = y then 0 else 2
  | cell x, marker m | marker m, cell x => if coord x m.1 = m.2 then 1 else 3
  | marker m, marker n =>
    if m = n then 0 else if m.1 = n.1 then 4 else 2

def radius : Body p → ℕ
  | anchor => 3
  | vert _ => 1
  | horiz _ => 2

def within : Body p → Body p → ℕ
  | anchor, anchor => 0
  | vert _, anchor | anchor, vert _ => 2
  | horiz _, anchor | anchor, horiz _ => 1
  | vert i, vert j | horiz i, horiz j => if i = j then 0 else 1
  | vert i, horiz j | horiz j, vert i => if i = j then 3 else 2

def blocks (a b : Fin f × Body p) : ℕ :=
  if a.1 = b.1 then within a.2 b.2 else radius a.2 + radius b.2

def link (i : Fin p) : Body p → ℕ
  | anchor => 4
  | vert j => if i = j then 2 else 3
  | horiz j => if i = j then 5 else 4

def spoke (u : Secret h f p) (x : Point h) (a : Fin f × Body p) : ℕ :=
  match x with
  | center => radius a.2
  | root | marker _ => 2 + radius a.2
  | cell w => link (u (w, a.1)) a.2

def raw (u : Secret h f p) : Label h f p → Label h f p → ℕ
  | .inl x, .inl y => base x y
  | .inr a, .inr b => blocks a b
  | .inl x, .inr a | .inr a, .inl x => spoke u x a

noncomputable def d (u : Secret h f p) : Table (Label h f p) :=
  fun x y => raw u x y

/-- Each query is either constant or tests one candidate at one coordinate. -/
theorem test (x y : Label h f p) :
    (∀ u v : Secret h f p, d u x y = d v x y) ∨
    ∃ i j, ∀ u v : Secret h f p, (u i = j ↔ v i = j) → d u x y = d v x y := by
  have step (z : Point h) (a : Fin f × Body p) :
      (∀ u v : Secret h f p, spoke u z a = spoke v z a) ∨
      ∃ i j, ∀ u v : Secret h f p, (u i = j ↔ v i = j) → spoke u z a = spoke v z a := by
    cases z with
    | cell w =>
      obtain ⟨b,t⟩ := a
      cases t with
      | anchor => exact .inl fun _ _ => rfl
      | vert j | horiz j =>
        exact .inr ⟨(w, b), j, fun u v eq => by simp only [spoke, link, eq]⟩
    | _ => exact .inl fun _ _ => rfl
  cases x <;> cases y
  · exact .inl fun _ _ => rfl
  · simpa only [d, raw, Nat.cast_inj] using step _ _
  · simpa only [d, raw, Nat.cast_inj] using step _ _
  · exact .inl fun _ _ => rfl

theorem separated {u v : Secret h f p} (hneq : u ≠ v) :
    ∃ x y, 1 ≤ |d u x y - d v x y| := by
  obtain ⟨⟨x,b⟩, he⟩ := Function.ne_iff.mp hneq
  refine ⟨.inl (cell x), .inr (b, vert (u (x, b))), ?_⟩
  norm_num [d, raw, spoke, link, Ne.symm he]

end Grid
end Recover
