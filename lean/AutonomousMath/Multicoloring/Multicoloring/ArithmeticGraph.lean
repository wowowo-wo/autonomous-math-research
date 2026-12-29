import Multicoloring.Basic

/-! Undirected comparison and addition graph at rate three. -/

namespace Multicoloring.Arithmetic

structure Data (ι κ : Type) where
  D : κ → Fin 3 → ι
  o : ι

namespace Data

abbrev Label (ι κ : Type) := ι ⊕ κ × Fin 3
abbrev Vertex (ι κ : Type) := Fin 3 ⊕ (Label ι κ × Fin 3 × Fin 3) ⊕ (κ × Fin 3 × Bool) ⊕ κ

variable {ι κ : Type} (g : Data ι κ)

def Solves (d s : ℕ) (x : ι → ℕ) : Prop :=
  (∀ i, x i ≤ d) ∧ x g.o = d ∧ ∀ k, x (g.D k 0)+x (g.D k 1) ≤ x (g.D k 2) ∧
    x (g.D k 2) ≤ x (g.D k 0)+x (g.D k 1)+s

def axis (i : Fin 3) : Vertex ι κ := .inl i
def port (l : Label ι κ) (i j : Fin 3) : Vertex ι κ := .inr (.inl (l,i,j))
def check (k : κ) (i : Fin 3) (b : Bool) : Vertex ι κ := .inr (.inr (.inl (k,i,b)))
def mix (k : κ) : Vertex ι κ := .inr (.inr (.inr k))

def side (k : κ) (i : Fin 3) : Bool → Label ι κ
  | false => .inl (g.D k i)
  | true => .inr (k,i)

structure Edges (R : Vertex ι κ → Vertex ι κ → Prop) : Prop where
  axes : ∀ i j, i ≠ j → R (axis i) (axis j)
  support : ∀ l i j k, i ≠ k → j ≠ k → R (port l i j) (axis k)
  reverse : ∀ l i j, i ≠ j → R (port l i j) (port l j i)
  first : ∀ l, R (port l 0 1) (port l 1 2)
  second : ∀ l, R (port l 1 2) (port l 2 0)
  third : ∀ l, R (port l 2 0) (port l 0 1)
  full : R (axis 0) (port (.inl g.o) 0 1)
  restrict : ∀ k i b, R (check k i b) (axis 2)
  cmpA : ∀ k i b, R (check k i b) (port (g.side k i b) 0 2)
  cmpB : ∀ k i b, R (check k i b) (port (g.side k i (!b)) 2 1)
  ac : ∀ k, R (port (.inr (k,0)) 2 0) (port (.inr (k,2)) 0 1)
  bc : ∀ k, R (port (.inr (k,1)) 2 0) (port (.inr (k,2)) 0 1)
  ab : ∀ k, R (port (.inr (k,0)) 1 0) (port (.inr (k,1)) 2 0)
  mixA : ∀ k, R (mix k) (port (.inr (k,0)) 0 2)
  mixC : ∀ k, R (mix k) (port (.inr (k,2)) 0 1)
  mixB : ∀ k, R (mix k) (port (.inr (k,1)) 2 0)

def adj (i : Vertex ι κ) : Set (Vertex ι κ) :=
  {j | ∀ R : Vertex ι κ → Vertex ι κ → Prop, (∀ {x y}, R x y → R y x) →
    g.Edges R → R i j}

theorem permits {R : Vertex ι κ → Vertex ι κ → Prop}
    (sym : ∀ {i j}, R i j → R j i) (h : g.Edges R)
    {i j} (hij : j ∈ g.adj i) : R i j := hij R sym h


theorem symm {i j} (h : j ∈ g.adj i) : i ∈ g.adj j :=
  fun R s e => s (h R s e)

theorem contains : g.Edges (fun i j => j ∈ g.adj i) where
  axes i j h := fun _ _ e => e.axes i j h
  support l i j k h h' := fun _ _ e => e.support l i j k h h'
  reverse l i j h := fun _ _ e => e.reverse l i j h
  first l := fun _ _ e => e.first l
  second l := fun _ _ e => e.second l
  third l := fun _ _ e => e.third l
  full := fun _ _ e => e.full
  restrict k i b := fun _ _ e => e.restrict k i b
  cmpA k i b := fun _ _ e => e.cmpA k i b
  cmpB k i b := fun _ _ e => e.cmpB k i b
  ac k := fun _ _ e => e.ac k
  bc k := fun _ _ e => e.bc k
  ab k := fun _ _ e => e.ab k
  mixA k := fun _ _ e => e.mixA k
  mixB k := fun _ _ e => e.mixB k
  mixC k := fun _ _ e => e.mixC k

theorem irrefl (i) : i ∉ g.adj i := by
  intro h
  have f : g.Edges (fun x y => x ≠ y) := by
    constructor <;> intros <;> simp_all only [axis,port,check,mix,ne_eq,
      Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] <;> simp
  exact g.permits Ne.symm f h rfl

theorem nonisolated (x) : (g.adj x).Nonempty := by
  rcases x with i|⟨l,i,j⟩|⟨k,i,b⟩|k
  · exact ⟨_,g.contains.axes i (i+1) ((by decide : ∀ i : Fin 3, i ≠ i+1) i)⟩
  · obtain ⟨k,hi,hj⟩ := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
    exact ⟨_,g.contains.support l i j k hi hj⟩
  · exact ⟨_,g.contains.restrict k i b⟩
  · exact ⟨_,g.contains.mixA k⟩

end Data
end Multicoloring.Arithmetic
