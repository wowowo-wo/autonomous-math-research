import Recover.HostGrid

/-! # Shortest routes for every pair in the grid construction -/

namespace Recover.Grid.Gadget
open Network Point Body

variable {h f p : ℕ} (α : Code p) (u : Secret h f p)

/-- The edge sequence is required to have the prescribed length.
The scheme bounds in HostScheme ensure that no shorter one exists. -/
abbrev Reached := Route (layout α u) (d u)

private theorem from_center (x : Label h f p) : Reached α u (.inl center) x :=
  Route.direct (metric u) (.centerTo x) rfl

private theorem from_root (x : Point h) : Reached α u (.inl root) (.inl x) := by
  cases x with
  | root => exact Route.self (metric u) _
  | center => exact Route.flip (from_center α u _) (metric u)
  | cell x => exact Route.direct (metric u) (.rootCell x) rfl
  | marker m => exact Route.direct (metric u) (.rootMarker m) rfl

private theorem cell_marker (x : Cell h) (m : Marker h) :
    Reached α u (.inl (cell x)) (.inl (marker m)) := by
  obtain ⟨t, i⟩ := m
  by_cases hit : coord x t = i
  · subst i
    exact Route.direct (metric u) (.incidence x t) rfl
  · apply Route.via (Route.flip (from_root α u _) (metric u)) (from_root α u _)
    norm_num [d, raw, base, hit]

private theorem markers (m n : Marker h) :
    Reached α u (.inl (marker m)) (.inl (marker n)) := by
  by_cases same : m = n
  · subst n
    exact Route.self (metric u) _
  by_cases parallel : m.1 = n.1
  · apply Route.via (Route.flip (from_root α u _) (metric u)) (from_root α u _)
    norm_num [d, raw, base, same, parallel]
  obtain ⟨a, i⟩ := m
  obtain ⟨b, j⟩ := n
  change a ≠ b at parallel
  have alt : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
  rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Route.direct (metric u) (.crossing i j) rfl
  · apply Route.flip _ (metric u)
    exact Route.direct (metric u) (.crossing j i) rfl

private theorem points (x y : Point h) : Reached α u (.inl x) (.inl y) := by
  cases x <;> cases y <;>
    try first
    | exact from_center α u _
    | exact from_root α u _
    | exact Route.flip (from_center α u _) (metric u)
    | exact Route.flip (from_root α u _) (metric u)
    | exact cell_marker α u _ _
    | exact Route.flip (cell_marker α u _ _) (metric u)
    | exact markers α u _ _
  rename_i a b
  by_cases he : a = b
  · subst b
    exact Route.self (metric u) _
  · apply Route.via (Route.flip (from_root α u _) (metric u)) (from_root α u _)
    norm_num [d, raw, base, he]

private theorem from_anchor (b : Fin f) (x : Body p) :
    Reached α u (.inr (b,anchor)) (.inr (b,x)) := by
  cases x with
  | anchor => exact Route.self (metric u) _
  | vert i => exact Route.direct (metric u) (.anchorTo b false i) rfl
  | horiz i => exact Route.direct (metric u) (.anchorTo b true i) rfl

private theorem like (b : Fin f) (s : Bool) (i j : Fin p) :
    Reached α u (.inr (b,side s i)) (.inr (b,side s j)) := by
  by_cases eq : i = j
  · subst j
    exact Route.self (metric u) _
  refine Route.star (a := (b,s,none)) (.star b s i) (.star b s j) rfl rfl ?_
  cases s <;> norm_num [d, raw, blocks, side, within, eq]

private theorem unlike (b : Fin f) (i j : Fin p) :
    Reached α u (.inr (b, vert i)) (.inr (b, horiz j)) := by
  by_cases eq : i = j
  · subst j
    apply Route.via (Route.flip (from_center α u _) (metric u)) (from_center α u _)
    norm_num [d, raw, blocks, within, spoke, radius]
  have sep : ∃ t, coord (α i) t ≠ coord (α j) t := by
    by_cases a : (α i).1 = (α j).1
    · exact ⟨1, show (α i).2 ≠ (α j).2 from fun b => eq (α.injective (Prod.ext a b))⟩
    · exact ⟨0, a⟩
  obtain ⟨t, ne⟩ := sep
  refine Route.bridge (a := (b,false,some (t,coord (α i) t)))
    (b := (b,true,some (t,coord (α j) t)))
    (.port b false i t) (.link b t (coord (α i) t) (coord (α j) t)) (.port b true j t)
    rfl ?_ rfl ?_
  · simp [layout, ne]
  · norm_num [d, raw, blocks, within, eq]

private theorem internal (b : Fin f) (x y : Body p) :
    Reached α u (.inr (b,x)) (.inr (b,y)) := by
  cases x <;> cases y <;>
    first
    | exact from_anchor α u _ _
    | exact Route.flip (from_anchor α u _ _) (metric u)
    | exact like α u b false _ _
    | exact like α u b true _ _
    | exact unlike α u b _ _
    | exact Route.flip (unlike α u b _ _) (metric u)

private theorem bodies (b c : Fin f) (x y : Body p) :
    Reached α u (.inr (b,x)) (.inr (c,y)) := by
  by_cases eq : b = c
  · subst c
    exact internal α u b x y
  apply Route.via (Route.flip (from_center α u _) (metric u)) (from_center α u _)
  simp [d, raw, blocks, spoke, eq]

private theorem mixed (x : Point h) (b : Fin f) (v : Body p) :
    Reached α u (.inl x) (.inr (b,v)) := by
  cases x with
  | center => exact from_center α u _
  | root | marker _ =>
    apply Route.via (Route.flip (from_center α u _) (metric u)) (from_center α u _)
    simp [d, raw, base, spoke]
  | cell x =>
    have chosen : Reached α u (.inl (cell x)) (.inr (b, vert (u (x,b)))) :=
      Route.direct (metric u) (.chosen x b) rfl
    apply Route.via chosen (internal α u b _ _)
    cases v <;> norm_num [d, raw, spoke, link, blocks, within] <;> split_ifs <;> norm_num

theorem routes (x y : Label h f p) : Reached α u x y := by
  rcases x with x | ⟨b,x⟩ <;> rcases y with y | ⟨c,y⟩
  · exact points α u x y
  · exact mixed α u x c y
  · exact Route.flip (mixed α u y b x) (metric u)
  · exact bodies α u b c x y

end Recover.Grid.Gadget
