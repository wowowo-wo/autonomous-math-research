import RankFour.CycleData
import RankFour.MagicClique
import RankFour.Minrank

/-! The conflict graph H of a family of four-cycle tests. Its complement is the side information
graph. Only axes are shared between the parity squares. -/

namespace RankFour.CycleGraph.Data

open Module

variable {I T : Type} (g : Data I T)

abbrev Private := {v : Magic.Vertex // v.1 ≠ (false, 0)}
abbrev Vertex (_g : Data I T) := Slot ⊕ (I × Private) ⊕ T

def axis (i : Slot) : g.Vertex := .inl i
def test (t : T) : g.Vertex := .inr (.inr t)

def offset : Magic.Outcome → Slot
  | (false,false) => 0
  | (true,false) => 1
  | (false,true) => 2
  | (true,true) => 3

def loc (j : I) (b : Magic.Outcome) : Slot := g.slot j + offset b

def cell (j : I) (v : Magic.Vertex) : g.Vertex :=
  if h : v.1 = (false,0) then g.axis (g.loc j v.2) else .inr (.inl (j, ⟨v,h⟩))

def port (t : T) (i : Slot) : g.Vertex := g.cell (g.wire t i) (Magic.output (g.neg t i))

def adj (x : g.Vertex) : Set g.Vertex := {y |
    (∃ j a b, x = g.cell j a ∧ y = g.cell j b ∧ b ∈ Magic.neighbors a) ∨
    (∃ t i, x = g.test t ∧ y = g.port t i) ∨
    (∃ t i, y = g.test t ∧ x = g.port t i) ∨
    (∃ i j, x = g.axis i ∧ y = g.axis j ∧ i ≠ j)}

theorem cell_base (j : I) (b : Magic.Outcome) :
    g.cell j ((false,0),b) = g.axis (g.loc j b) := rfl

@[simp] theorem cell_src (j : I) : g.cell j (Magic.base false) = g.axis (g.slot j) := by
  change g.axis (g.slot j + 0) = _
  rw [add_zero]

@[simp] theorem cell_dst (j : I) : g.cell j (Magic.base true) = g.axis (g.slot j + 1) := rfl

theorem cell_adj (j : I) {a b : Magic.Vertex} (h : b ∈ Magic.neighbors a) :
    g.cell j b ∈ g.adj (g.cell j a) := Or.inl ⟨j,a,b,rfl,rfl,h⟩

theorem test_adj (t : T) (i : Slot) : g.port t i ∈ g.adj (g.test t) :=
  Or.inr (Or.inl ⟨t,i,rfl,rfl⟩)

theorem symm {x y : g.Vertex} (h : y ∈ g.adj x) : x ∈ g.adj y := by
  rcases h with ⟨j,a,b,rfl,rfl,h⟩ | h | h | h
  · exact g.cell_adj j (Magic.symm h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · obtain ⟨i,j,rfl,rfl,n⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨j,i,rfl,rfl,n.symm⟩))

theorem loc_injective (j : I) : Function.Injective (g.loc j) := by
  intro a b h
  have step : ∀ a b, offset a = offset b → a = b := by decide
  exact step _ _ (add_left_cancel h)

theorem axis_adj {i j : Slot} (h : i ≠ j) : g.axis j ∈ g.adj (g.axis i) :=
  Or.inr (Or.inr (Or.inr ⟨i,j,rfl,rfl,h⟩))

theorem cell_injective (j : I) : Function.Injective (g.cell j) := by
  intro a b e
  unfold cell axis at e
  split at e <;> split at e
  · rename_i ha hb
    exact Prod.ext (ha.trans hb.symm) (g.loc_injective j (Sum.inl.inj e))
  · contradiction
  · contradiction
  · exact congrArg Subtype.val (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj e)))

theorem irrefl (x : g.Vertex) : x ∉ g.adj x := by
  have diff (t : T) (i : Slot) : g.test t ≠ g.port t i := by
    simp [test, port, cell, Magic.output]
  rintro (⟨j,a,b,rfl,h,edge⟩ | ⟨t,i,rfl,h⟩ | ⟨t,i,rfl,h⟩ | ⟨i,j,rfl,h,n⟩)
  · obtain rfl := g.cell_injective j h
    exact Magic.irrefl _ edge
  · exact diff t i h
  · exact diff t i h
  · exact n (Sum.inl.inj h)

theorem card_vertices [Fintype I] [Fintype T] :
    Fintype.card g.Vertex = 4 + (Fintype.card I * 20 + Fintype.card T) := by
  have cp : Fintype.card Private = 20 := by decide
  simp [Vertex, Fintype.card_sum, Fintype.card_prod, cp, Slot]

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {S : g.Vertex → Submodule K V} {d : ℕ}

theorem cell_fits (fit : Fits (Single g.adj) d S) (j : I) :
    Fits (Single Magic.neighbors) d (S ∘ g.cell j) := by
  refine ⟨fun a => fit.1 _, ?_⟩
  rintro a U (rfl : U = Magic.neighbors a)
  apply (fit.2 (g.cell j a) _ rfl).mono_right
  refine iSup_le fun b => iSup_le fun h => ?_
  change S (g.cell j b) ≤ _
  exact le_iSup_of_le (g.cell j b) (le_iSup (fun _ : g.cell j b ∈ g.adj (g.cell j a) => S (g.cell j b))
    (g.cell_adj j h))

end RankFour.CycleGraph.Data
