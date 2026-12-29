import Multicoloring.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Set.Card

/-! Splitting the incidences of a graph with four full axes.
A triangle controls two terminals. The three links to the next triangle
are shared between those terminals. Wrapping the chain gives degree five. -/

namespace Multicoloring

structure Wiring {ι : Type} (U : ι → Set ι) (D : Type) where
  src : D → ι
  onto : Function.Surjective src
  rev : D → D
  flip : Function.Involutive rev
  edge : ∀ d, src (rev d) ∈ U (src d)
  diff : ∀ d, rev d ≠ d
  covers : ∀ i j, j ∈ U i → ∃ d, src d = i ∧ src (rev d) = j
  next : Equiv.Perm D
  same : ∀ d, src (next d) = src d
  move : ∀ d, next d ≠ d
  active : D → Prop
  propagate : ∀ {M : Type} (f : D → M), (∀ d, active d → f (next d) = f d) →
    ∀ d e, src d = src e → f d = f e

namespace Wiring

variable {ι D : Type} {U : ι → Set ι} (w : Wiring U D)

abbrev Vertex (D : Type) := D × (Bool ⊕ Fin 3)

def side (i : Fin 3) : Bool := decide (i ≠ 0)
def a (d : D) (b : Bool) : Vertex D := (d,.inl b)
def c (d : D) (i : Fin 3) : Vertex D := (d,.inr i)

def link (d : D) (b : Bool) (e : D) (i : Fin 3) : Prop :=
  d = e ∨ w.active d ∧ w.next d = e ∧ b = side i

def adj (x : Vertex D) : Set (Vertex D) := {y |
  match x.2, y.2 with
  | .inl b, .inl b' => b = false ∧ b' = false ∧ w.rev x.1 = y.1
  | .inl b, .inr i => w.link x.1 b y.1 i
  | .inr i, .inl b => w.link y.1 b x.1 i
  | .inr i, .inr j => x.1 = y.1 ∧ i ≠ j}

theorem symm {x y : Vertex D} (h : y ∈ w.adj x) : x ∈ w.adj y := by
  rcases x with ⟨d,b|i⟩ <;> rcases y with ⟨e,g|j⟩
  · obtain ⟨rfl,rfl,he⟩ := (show b = false ∧ g = false ∧ w.rev d = e from h)
    exact ⟨rfl,rfl,he ▸ w.flip d⟩
  · exact h
  · exact h
  · exact ⟨h.1.symm,h.2.symm⟩

theorem irrefl (x : Vertex D) : x ∉ w.adj x := by
  rcases x with ⟨d,b|i⟩
  · exact fun h => w.diff d h.2.2
  · exact fun h => h.2 rfl

def neighbors : Vertex D → Fin 5 → Vertex D
  | (d,.inl false) => ![c d 0,c d 1,c d 2,c (w.next d) 0,a (w.rev d) false]
  | (d,.inl true) => ![c d 0,c d 1,c d 2,c (w.next d) 1,c (w.next d) 2]
  | (d,.inr i) => ![c d (i+1),c d (i+2),a d false,a d true,a (w.next.symm d) (side i)]

private theorem prev_ne (d : D) : w.next.symm d ≠ d := by
  intro eq
  exact w.move d ((congrArg w.next eq.symm).trans (w.next.apply_symm_apply d))

private theorem distinct (z : Vertex D) : Function.Injective (w.neighbors z) := by
  have ne (i : Fin 3) : i + 1 ≠ i + 2 := by revert i; decide
  rcases z with ⟨d,(_|_)|i⟩ <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [neighbors, a, c, w.move d, (w.move d).symm, w.prev_ne d, (w.prev_ne d).symm,
      ne, fun i => (ne i).symm]

private theorem subset (z : Vertex D) : w.adj z ⊆ Set.range (w.neighbors z) := by
  rintro ⟨e,b|j⟩ h <;> rcases z with ⟨d,f|i⟩
  · obtain ⟨rfl,rfl,rfl⟩ := (show f = false ∧ b = false ∧ w.rev d = e from h)
    exact ⟨4,rfl⟩
  · rcases (show w.link e b d i from h) with rfl|⟨_,eq,rfl⟩
    · cases b
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · exact ⟨4, by rw [← eq]; simp [neighbors, a]⟩
  · rcases (show w.link d f e j from h) with rfl|⟨_,rfl,rfl⟩
    · cases f <;> fin_cases j
      all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
    · fin_cases j
      · exact ⟨3,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  · obtain ⟨rfl,n⟩ := (show d = e ∧ i ≠ j from h)
    have step : ∀ u v : Fin 3, u ≠ v → u+1 = v ∨ u+2 = v := by decide
    rcases step i j n with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem degree_le (z : Vertex D) : (w.adj z).ncard ≤ 5 := by
  apply (Set.ncard_le_ncard (w.subset z) (Set.finite_range _)).trans
  rw [Set.ncard_range_of_injective (w.distinct z), Nat.card_fin]

theorem regular (full : ∀ d, w.active d) (z : Vertex D) : (w.adj z).ncard = 5 := by
  have eq : w.adj z = Set.range (w.neighbors z) := by
    refine Set.Subset.antisymm (w.subset z) ?_
    rintro _ ⟨k,rfl⟩
    rcases z with ⟨d,(_|_)|i⟩
    · fin_cases k
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨full _,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl⟩
    · fin_cases k
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨full _,rfl,rfl⟩
      · exact Or.inr ⟨full _,rfl,rfl⟩
    · fin_cases k
      · exact ⟨rfl,(by decide : ∀ j : Fin 3, j ≠ j+1) i⟩
      · exact ⟨rfl,(by decide : ∀ j : Fin 3, j ≠ j+2) i⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨full _,w.next.apply_symm_apply d,rfl⟩
  rw [eq,Set.ncard_range_of_injective (w.distinct z),Nat.card_fin]

end Wiring
end Multicoloring
