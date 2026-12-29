import HubLabels.Price
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! Connectivity inside a finite set and the vertices visited by an elimination order. -/
namespace HubLabels
variable {V : Type*}

inductive Route (G : SimpleGraph V) (U : Finset V) (x : V) : V → Prop
  | start (hx : x ∈ U) : Route G U x x
  | step {y z : V} (prior : Route G U x y) (edge : G.Adj y z) (hz : z ∈ U) :
      Route G U x z

def Together (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Route G U x y

def ClosedIn (G : SimpleGraph V) (N U : Finset V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ N, G.Adj x y → y ∈ U

structure Piece (G : SimpleGraph V) (N U : Finset V) : Prop where
  sub : U ⊆ N
  ne : U.Nonempty
  joined : Together G U
  closed : ClosedIn G N U

noncomputable def hood (G : SimpleGraph V) (W U : Finset V) : Finset V := by
  classical
  exact W.filter fun y => y ∈ U ∨ ∃ x ∈ U, G.Adj x y

/-- Smaller rank is queried first. -/
noncomputable def hubs (G : SimpleGraph V) (U : Finset V) (r : V → ℕ) (x : V) : Finset V := by
  classical
  exact U.filter fun v => Route G (U.filter fun y => r v ≤ r y) x v

def GoodOrder (G : SimpleGraph V) (U : Finset V) (c b : V → ℝ) : Prop :=
  ∃ r : V → ℕ, Set.InjOn r (↑U : Set V) ∧ ∀ x ∈ U, price c (hubs G U r x) ≤ b x

variable {G : SimpleGraph V} {U N S T : Finset V} {x y z : V}

theorem hubs_mem {r : V → ℕ} : y ∈ hubs G U r x ↔
    y ∈ U ∧ Route G (U.filter fun v => r y ≤ r v) x y := by
  classical
  simp only [hubs, Finset.mem_filter]

theorem hubs_sub (G : SimpleGraph V) (U : Finset V) (r : V → ℕ) (x : V) :
    hubs G U r x ⊆ U := fun _ h => (hubs_mem.mp h).1

theorem Route.left (p : Route G U x y) : x ∈ U := by
  induction p with
  | start h => exact h
  | step _ _ _ ih => exact ih

theorem Route.right (p : Route G U x y) : y ∈ U := by
  cases p with
  | start h => exact h
  | step _ _ h => exact h

theorem Route.mono (p : Route G U x y) (h : U ⊆ N) : Route G N x y := by
  induction p with
  | start a => exact .start (h a)
  | step _ e a ih => exact .step ih e (h a)

theorem Route.trans (p : Route G U x y) (t : Route G U y z) : Route G U x z := by
  induction t with
  | start => exact p
  | step _ e h ih => exact .step ih e h

theorem Route.symm (p : Route G U x y) : Route G U y x := by
  induction p with
  | start h => exact .start h
  | step a e h ih => exact (Route.step (.start h) e.symm a.right).trans ih

theorem ClosedIn.follow (hc : ClosedIn G N U) (hx : x ∈ U) (p : Route G N x y) :
    y ∈ U := by
  induction p with
  | start => exact hx
  | step _ e h ih => exact hc _ ih _ h e

theorem Piece.nest (h : Piece G N U) (j : Together G T) (s : T ⊆ N)
    (m : ¬ Disjoint U T) : T ⊆ U := by
  obtain ⟨x,hx,tx⟩ := Finset.not_disjoint_iff.mp m
  exact fun y ty => h.closed.follow hx ((j x tx y ty).mono s)

theorem Piece.eq_of_hit (a : Piece G N U) (b : Piece G N T) (m : ¬ Disjoint U T) :
    U = T :=
  Finset.Subset.antisymm (b.nest a.joined a.sub (fun d => m d.symm)) (a.nest b.joined b.sub m)

theorem exists_piece (G : SimpleGraph V) (hx : x ∈ N) :
    ∃ U, Piece G N U ∧ x ∈ U := by
  classical
  let U := N.filter fun y => Route G N x y
  have mem (y : V) : y ∈ U ↔ Route G N x y := by
    exact ⟨fun a => (Finset.mem_filter.mp a).2,fun a => Finset.mem_filter.mpr ⟨a.right,a⟩⟩
  have root := (mem x).mpr (.start hx)
  have via (y : V) (h : Route G N x y) : Route G U x y := by
    induction h with
    | start => exact .start root
    | step a e b ih => exact ih.step e ((mem _).mpr (a.step e b))
  exact ⟨U,⟨Finset.filter_subset _ _,⟨x,root⟩,
    fun a ha b hb => (via _ ((mem _).mp ha)).symm.trans (via _ ((mem _).mp hb)),
    fun a ha b hb e => (mem _).mpr (((mem _).mp ha).step e hb)⟩,root⟩

end HubLabels
