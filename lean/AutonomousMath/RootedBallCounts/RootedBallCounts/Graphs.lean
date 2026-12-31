import RootedBallCounts.Balls
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace RootedBallCounts
namespace Graphs
open SimpleGraph Distances
noncomputable section
open scoped Classical
variable {V D X : Type} {W : D → Type} {G : SimpleGraph V}

def metric (c : G.Connected) : Distances V :=
  ⟨G.dist,fun _ => dist_self,fun _ _ => dist_comm,fun _ _ _ => c.dist_triangle⟩

theorem separation (c : G.Connected) : (metric c).Separated :=
  fun _ _ h => c.dist_eq_zero_iff.mp h

theorem geodesic (c : G.Connected) : (metric c).Geodesic := by
  intro x y i hi
  change i ≤ G.dist x y at hi
  obtain ⟨p,eq⟩ := c.exists_walk_length_eq_dist x y
  have t := dist_le (p.take i)
  have d := dist_le (p.drop i)
  rw [Walk.take_length,eq,inf_eq_left.mpr hi] at t
  rw [Walk.drop_length,eq] at d
  have h := c.dist_triangle (u := x) (v := p.getVert i) (w := y)
  exact ⟨p.getVert i,show G.dist x (p.getVert i) = i by omega,
    show G.dist x y = i + G.dist (p.getVert i) y by omega⟩

def closed (G : SimpleGraph V) (x : V) (R : ℕ) := {y | G.dist x y ≤ R}

/-- A ball means the induced graph, with its central vertex distinguished. -/
def Allowed (K : ∀ d, SimpleGraph (W d)) (root : ∀ d, W d)
    (R : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ d, ∃ f : K d ≃g G.induce (closed G x R), (f (root d)).val = x

theorem listed {K : ∀ d, SimpleGraph (W d)} {root : ∀ d, W d} {R : ℕ}
    (c : G.Connected) (conn : ∀ d, (K d).Connected) (allow : Allowed K root R G) :
    Listed (fun d => metric (conn d)) root R (metric c) := by
  intro p
  obtain ⟨d,f,hr⟩ := allow p
  refine ⟨d,⟨⟨fun u => (f u).val,hr,fun _ _ h => f.injective (Subtype.ext h),?_,?_⟩⟩⟩
  · intro x
    constructor
    · intro h
      obtain ⟨u,hu⟩ := f.surjective (⟨x,h⟩ : closed G p R)
      exact ⟨u,congrArg Subtype.val hu⟩
    · rintro ⟨u,rfl⟩
      exact (f u).property
  · intro x y
    exact dist_eq_one_iff_adj.trans (f.map_adj_iff.symm.trans
      (induce_adj.trans dist_eq_one_iff_adj.symm))

theorem different (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j) :
    Different (fun i => metric (conn i)) := by
  rintro i j ⟨w,hw⟩
  exact distinct i j ⟨⟨w,fun {x y} => (dist_eq_one_iff_adj.symm.trans
    ((hw x y).symm.trans dist_eq_one_iff_adj))⟩⟩

variable [Fintype V]

theorem degree_cap (c : G.Connected) (x : V) :
    ((metric c).unit x).card ≤ G.degree x + 1 := by
  have h : (metric c).unit x ⊆ insert x (G.neighborFinset x) := by
    intro y hy
    rw [mem_unit] at hy
    change G.dist x y ≤ 1 at hy
    simp only [Finset.mem_insert,mem_neighborFinset]
    rcases Nat.eq_zero_or_pos (G.dist x y) with z | z
    · exact .inl (c.dist_eq_zero_iff.mp z).symm
    · exact .inr (dist_eq_one_iff_adj.mp (by omega))
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

variable [Nonempty V] [Fintype X] [Fintype D] [∀ d, Fintype (W d)]
variable {R s q k m : ℕ}

/-- Explicit dictionary bound for a family of pairwise nonisomorphic connected
simple graphs. The two integer budgets are for short and ordinary links. -/
theorem finite_count (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (K : ∀ d, SimpleGraph (W d)) (root : ∀ d, W d)
    (chartConn : ∀ d, (K d).Connected)
    (size : ∀ d, Fintype.card (W d) ≤ Fintype.card V)
    (allow : ∀ i, Allowed K root R (E i))
    (scale : 10000*s ≤ R) (hs : 10^7 ≤ s)
    (hq : 2 * budget (Fintype.card V) s ≤ q)
    (Δ : ℕ) (degree : ∀ i x, (E i).degree x ≤ Δ)
    (r e : ℝ) (hr : 0 < r) (hr' : r < 1) (he0 : 0 ≤ e) (he : (1-r^s)*e = r^s)
    (limit : min ((1-r^2) * Fintype.card V * (1 + q*e) / r^2 +
        2 * (Fintype.card V * (overlapCap : ℝ)) / ((s+1 : ℕ) : ℝ))
        ((Fintype.card V : ℝ) * Δ) ≤ (k : ℝ))
    (exception : 2 * (Fintype.card V * (overlapCap : ℝ)) / ((s+1 : ℕ) : ℝ) ≤ (m : ℝ)) :
    Fintype.card X ≤ Fintype.card D +
      (Fintype.card D ^ q * (300*s+1)^q) *
        (((q*(q^7))*(q*(q^7))+1)^k *
         ((q*Fintype.card V)*(q*Fintype.card V)+1)^m) := by
  have cg := fun d => geodesic (chartConn d)
  exact counting (fun i => metric (conn i)) (Classical.arbitrary V)
    (fun i => geodesic (conn i)) (fun i => separation (conn i))
    (different E conn distinct) cg size
    (fun i => (listed (conn i) chartConn (allow i)).observed
      (geodesic (conn i)) (separation (conn i)) cg (fun d => separation (chartConn d)) scale)
    hs hq Δ (fun i x => (degree_cap (conn i) x).trans (Nat.succ_le_succ (degree i x)))
    r e hr hr' he0 he limit exception

end
end Graphs
end RootedBallCounts
