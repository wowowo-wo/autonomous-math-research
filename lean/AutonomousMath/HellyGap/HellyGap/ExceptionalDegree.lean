import HellyGap.ExceptionalDoubleLog
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # The double logarithm of the maximum degree

In a family with least error `t` we may take an optimal center as the
anchor with radius `t`. If a better error were impossible, it would
suffice to test one constraint for each point in the ball of radius
`2*t` about the anchor. This gives a bound independent of the diameter.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {T J n t : ℕ}

/-- A local cardinality bound at a single optimal center suffices. -/
theorem local_error (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (x : I → V) (r : I → ℕ) (comp : ∀ i j, G.dist (x i) (x j) ≤ r i + r j)
    (w : V) (hw : ∀ i, G.dist (x i) w ≤ r i + t) (lo : ∀ i, t ≤ r i)
    (least : ∀ l, (∃ y, ∀ i, G.dist (x i) y ≤ r i + l) → t ≤ l)
    (P : Finset V) (size : P.card ≤ 2^(2^n))
    (cover : ∀ y, G.dist w y ≤ 2*t → y ∈ P) :
    t ≤ T+(3*n+4)*(2*T+J) := by
  classical
  by_contra no
  have failed (p : ↥P) : ∃ i, r i + (T+(3*n+4)*(2*T+J)) < G.dist (x i) p.val := by
    by_contra none
    exact no (least _ ⟨p.val, fun i => Nat.le_of_not_gt (fun hi => none ⟨i, hi⟩)⟩)
  choose i hi using failed
  have near (p : ↥P) : G.dist w (x (i p)) ≤ t + r (i p) := by
    rw [SimpleGraph.dist_comm, Nat.add_comm]
    exact hw (i p)
  have count : Fintype.card ↥P ≤ 2^(2^n) := by simpa using size
  have sample : T+2*(n+2)*(2*T+J) ≤ T+(3*n+4)*(2*T+J) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  obtain ⟨y, hy, solved⟩ := Majority.anchored_constraints (a := 0) hg tr eq
    (fun p => x (i p)) (fun p => r (i p)) w t (fun p => lo (i p)) near
    (fun p q => comp (i p) (i q)) P size count
    (fun v hv => ⟨v, cover v (by omega), by simp⟩)
  let p : ↥P := ⟨y, cover y (by omega)⟩
  exact (hi p).not_ge (solved p)

variable [Fintype V] [DecidableRel G.Adj]

/-- A ball of radius `k` lies in a set of size at most `(Δ+1)^k`. -/
theorem ball_card_bound (hg : G.Connected) (z : V) (k : ℕ) :
    ∃ P : Finset V, P.card ≤ (G.maxDegree+1)^k ∧ ∀ v, G.dist z v ≤ k → v ∈ P := by
  classical
  induction k with
  | zero =>
    refine ⟨{z}, by simp, fun v hv => ?_⟩
    exact Finset.mem_singleton.mpr (hg.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)).symm
  | succ k ih =>
    obtain ⟨P, size, cover⟩ := ih
    let step := fun v => insert v (G.neighborFinset v)
    have card (v : V) (_ : v ∈ P) : (step v).card ≤ G.maxDegree + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (G.degree_le_maxDegree v) _)
    refine ⟨P.biUnion step, ?_, fun v hv => ?_⟩
    · rw [Nat.pow_succ]
      exact (Finset.card_biUnion_le_card_mul P step _ card).trans (Nat.mul_le_mul_right _ size)
    obtain ⟨p, hp, h⟩ := split_distance (a := k) (b := 1) hg hv
    refine Finset.mem_biUnion.mpr ⟨p, cover p hp, Finset.mem_insert.mpr ?_⟩
    rw [SimpleGraph.dist_comm] at h
    rcases Nat.eq_or_lt_of_le h with one | zero
    · exact Or.inr ((G.mem_neighborFinset p v).mpr (SimpleGraph.dist_eq_one_iff_adj.mp one))
    · exact Or.inl (hg.dist_eq_zero_iff.mp (by omega : G.dist p v = 0)).symm

/-- When both tests cost at most one, the gap grows at most doubly
logarithmically in the maximum degree, regardless of graph order. -/
theorem helly_gap_degree (hg : G.Connected) (tr : ThreeBalls G 1) (eq : EqualRadius G 1) :
    hellyGap G ≤ 18*Nat.clog 2 (Nat.clog 2 (G.maxDegree+1)) + 134 := by
  apply hellyGap_le
  intro I x r comp
  obtain ⟨t, w, hw, lo, least⟩ := least_error hg x r comp
  obtain ⟨P, size, cover⟩ := ball_card_bound hg w (2*t)
  let k := Nat.clog 2 (Nat.clog 2 (G.maxDegree+1))
  let d := t/18 + 6
  have deg : G.maxDegree + 1 ≤ 2^(2^k) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_pow_clog (by decide : 1 < 2) _))
  have radius : 2*t ≤ 2^d := by
    have := Nat.lt_pow_self (n := t/18) (by decide : 1 < 2)
    unfold d
    rw [Nat.pow_add, show (2:ℕ)^6 = 64 by decide]
    omega
  have count : P.card ≤ 2^(2^(k+d)) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact (size.trans (Nat.pow_le_pow_left deg _)).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) radius)
  have ht := local_error hg tr eq x r comp w hw lo least P count cover
  unfold d k at ht
  exact ⟨w, fun i => (hw i).trans (by omega)⟩

end HellyGap
