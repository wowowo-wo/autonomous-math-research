import RootedBallCounts.UpperPieceCount
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Dictionary counting with strong-diameter partitions, for either
connected or disconnected graphs. Reachability is explicit in the balls. -/
namespace RootedBallCounts.Pieces
open Finset SimpleGraph
noncomputable section
open scoped Classical

variable {V I X D : Type*} [Fintype V] {R b k : ℕ}

def sphereBall (G : SimpleGraph V) (p : V) (R : ℕ) : Set V :=
  {x | G.Reachable p x ∧ G.dist p x ≤ R}

/-- Dictionary of charts embedded in a common set of positions. The root
is unnecessary in this argument. -/
def Allowed (G : SimpleGraph V) (R : ℕ) (K : D → SimpleGraph V) (U : D → Set V) : Prop :=
  ∀ p, ∃ d, Nonempty (G.induce (sphereBall G p R) ≃g (K d).induce (U d))

def chart (K : D → SimpleGraph V) (U : D → Set V) (d : D) (x y : V) :=
  x ∈ U d ∧ y ∈ U d ∧ (K d).Adj x y

def cut (G : SimpleGraph V) (p : V → I) : Finset (V × V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ p e.1 ≠ p e.2

structure Partition (G : SimpleGraph V) (I : Type*) (R : ℕ) where
  part : V → I
  center : I → V
  radius : ∀ x, x ∈ sphereBall G (center (part x)) R
  connected : ∀ x y, part x = part y → Relation.ReflTransGen (Inside G.Adj part) x y

variable {G : SimpleGraph V} {K : D → SimpleGraph V} {U : D → Set V}

theorem partition_view (p : Partition G I R) (allow : Allowed G R K U) :
    ∃ v : View G.Adj (chart K U) I, v.crossing = cut G p.part := by
  choose name iso using fun i => allow (p.center i)
  let f (i : I) := (iso i).some
  let e (i : I) := (f i).toEquiv.extendSubtype
  have ext (i : I) (x : V) (hx : x ∈ sphereBall G (p.center i) R) :
      e i x = (f i ⟨x,hx⟩).val := (f i).toEquiv.extendSubtype_apply_of_mem x hx
  have hit (i : I) (x : V) : e i x ∈ U (name i) ↔ x ∈ sphereBall G (p.center i) R := by
    constructor
    · intro h
      exact Classical.byContradiction (fun hn => (f i).toEquiv.extendSubtype_not_mem _ hn h)
    · exact (f i).toEquiv.extendSubtype_mem _
  have adj (i : I) (x y : V) (hx : x ∈ sphereBall G (p.center i) R)
      (hy : y ∈ sphereBall G (p.center i) R) :
      (K (name i)).Adj (e i x) (e i y) ↔ G.Adj x y := by
    rw [ext _ _ hx, ext _ _ hy]
    exact (f i).map_adj_iff
  have induced (x y : V) (eq : p.part x = p.part y) (h : G.Adj x y) :
      chart K U (name (p.part x)) (e (p.part x) x) (e (p.part x) y) := by
    have a := p.radius x
    have b := p.radius y
    rw [← eq] at b
    exact ⟨(hit _ _).mpr a,(hit _ _).mpr b,(adj _ _ _ a b).mpr h⟩
  have sound (i : I) (x y : V) (h : chart K U (name i) (e i x) (e i y)) : G.Adj x y :=
    (adj _ _ _ ((hit _ _).mp h.1) ((hit _ _).mp h.2.1)).mp h.2.2
  exact ⟨⟨p.part,name,e,p.connected,induced,sound⟩,rfl⟩

/-- Padded number of descriptions with at most b pieces and k directed
cut edges. Every piece is contained in a ball of the observed radius. -/
theorem partition_dictionary [Fintype X] [Fintype D] (E : X → SimpleGraph V)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (allow : ∀ i, Allowed (E i) R K U)
    (parts : ∀ i, ∃ p : Partition (E i) (Fin b) R, (cut (E i) p.part).card ≤ k) :
    Fintype.card X ≤ (Fintype.card D * Fintype.card V + 1)^b *
      ((b * (Fintype.card V * Fintype.card V) + 1)^k *
        (b * Fintype.card V * (b * Fintype.card V) + 1)^k) := by
  choose p hp using parts
  choose v hv using fun i => partition_view (p i) (allow i)
  have sep (i j : X) (h : ∃ f : V ≃ V, ∀ x y, (E i).Adj x y ↔ (E j).Adj (f x) (f y)) : i = j := by
    obtain ⟨f,hf⟩ := h
    exact distinct i j ⟨⟨f,fun {x y} => (hf x y).symm⟩⟩
  simpa only [Fintype.card_fin] using
    count (fun i => (E i).Adj) sep v (fun i => by rw [hv]; exact hp i : ∀ i, (v i).crossing.card ≤ k)

end
end RootedBallCounts.Pieces
