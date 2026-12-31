import DeckOne.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! Recording the two local coordinates of an edge in a list of rooted cards. -/
namespace DeckOne
open scoped Classical
noncomputable section

def triangleTriple (V : Type) : Triple (Sym2 V) where
  Rel := triangle
  flip := by
    rintro _ _ _ ⟨x,y,z,hxy,hxz,hyz,rfl,rfl,rfl⟩
    exact ⟨x,z,y,hxz,hxy,hyz.symm,rfl,rfl,Sym2.eq_swap⟩
  swap := by
    rintro _ _ _ ⟨x,y,z,hxy,hxz,hyz,rfl,rfl,rfl⟩
    exact ⟨y,x,z,hxy.symm,hyz,hxz,Sym2.eq_swap,rfl,rfl⟩
  apart := by
    rintro _ _ _ ⟨x,y,z,hxy,hxz,hyz,rfl,rfl,rfl⟩ he
    exact (Sym2.eq_iff.mp he).elim (fun h => hyz h.2) (fun h => hxz h.1)
  unique := by
    rintro _ _ _ _ ⟨x,y,z,hxy,hxz,hyz,rfl,rfl,rfl⟩ ⟨a,b,c,_,_,_,he,hf,rfl⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases Sym2.eq_iff.mp hf with ⟨h,k⟩ | ⟨h,k⟩ <;> grind

/-- A finite rooted graph, with its own vertex type. -/
structure RootCard where
  Vertex : Type
  [finite : Fintype Vertex]
  graph : SimpleGraph Vertex
  root : Vertex

variable {V I J : Type}

def ballOne (G : SimpleGraph V) (x : V) : Set V := insert x (G.neighborSet x)

def Fits (G : SimpleGraph V) (x : V) (C : RootCard) : Prop :=
  ∃ φ : (G.induce (ballOne G x)) ≃g C.graph, φ ⟨x, Set.mem_insert _ _⟩ = C.root

namespace Chart

/-- Orient the two records by a fixed choice depending only on the unordered pair. -/
def pack (f : V → V → V × V) (e : Sym2 V) : (V × V) × (V × V) :=
  (f e.out.1 e.out.2, f e.out.2 e.out.1)

lemma unpack {f g : V → V → V × V} {x y : V}
    (h : pack f s(x,y) = pack g s(x,y)) : f x y = g x y := by
  unfold pack at h
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(x,y)) with ⟨a,b⟩ | ⟨a,b⟩
  · simpa only [a,b] using congrArg Prod.fst h
  · simpa only [a,b] using congrArg Prod.snd h

variable (G : I → SimpleGraph V) (C : J → RootCard)

/-- Only cards that actually occur need a numbering in the ambient vertex type. -/
def used (j : J) : Prop := ∃ i x, Fits (G i) x (C j)

def number (j : J) (h : used G C j) : (C j).Vertex ↪ V :=
  Classical.choice (show Nonempty ((C j).Vertex ↪ V) from by
    obtain ⟨i,x,φ,_⟩ := h
    exact ⟨⟨fun a => (φ.symm a).val, fun _ _ he =>
      φ.symm.injective (Subtype.ext he)⟩⟩)

lemma compare {j k : J} (hj : used G C j) (hk : used G C k)
    (a b : (C j).Vertex) (c d : (C k).Vertex)
    (h : j = k)
    (ha : number G C j hj a = number G C k hk c)
    (hb : number G C j hj b = number G C k hk d) :
    (C j).graph.Adj a b ↔ (C k).graph.Adj c d := by
  subst k
  rw [(number G C j hj).injective ha, (number G C j hj).injective hb]

end Chart

open Chart in
/-- Two agreeing positive edge labels determine the answer on the third side.
The list and the choice of vertex names are shared across the whole family. -/
theorem chartData [Fintype V] [Fintype J] (G : I → SimpleGraph V) (C : J → RootCard)
    (hj : Fintype.card J ≤ Fintype.card V) (h : ∀ i x, ∃ j, Fits (G i) x (C j)) :
    ∃ D : Data (triangleTriple V) I ((V × V) × (V × V)), ∀ i e, D.yes i e ↔ e ∈ (G i).edgeSet := by
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hj
  choose card hcard using h
  have hu (i : I) (x : V) : used G C (card i x) := ⟨i, x, hcard i x⟩
  unfold Fits at hcard
  choose φ _ using hcard
  let pos (i : I) (x y : V) : V × V :=
    (code (card i x), if hy : y ∈ ballOne (G i) x then
      number G C _ (hu i x) (φ i x ⟨y,hy⟩) else x)
  refine ⟨{ yes := fun i e => e ∈ (G i).edgeSet
            label := fun i => pack (pos i)
            predict := ?_ }, fun _ _ => Iff.rfl⟩
  rintro i l _ _ _ ⟨x,y,z,_,_,_,rfl,rfl,rfl⟩ hiy hly ha hiz hlz hb
  have mem (m : I) (w : V) (hw : s(x,w) ∈ (G m).edgeSet) : w ∈ ballOne (G m) x :=
    Set.mem_insert_of_mem _ (((G m).mem_neighborSet x w).mpr ((G m).mem_edgeSet.mp hw))
  have hy := unpack ha
  have hz := unpack hb
  simp only [pos, dite_eq_left (mem i y hiy), dite_eq_left (mem l y hly), dite_eq_left (mem i z hiz),
    dite_eq_left (mem l z hlz), Prod.mk.injEq] at hy hz
  have hr := Chart.compare G C (hu i x) (hu l x) _ _ _ _ (code.injective hy.1) hy.2 hz.2
  rw [SimpleGraph.Iso.map_adj_iff, SimpleGraph.Iso.map_adj_iff] at hr
  exact hr

theorem chartCard (V : Type) [Fintype V] :
    Fintype.card ((V × V) × (V × V)) = Fintype.card V ^ 4 := by
  simp [Fintype.card_prod, pow_succ, Nat.mul_assoc]

end
end DeckOne
