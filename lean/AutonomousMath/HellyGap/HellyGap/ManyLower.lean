import HellyGap.ManyMetric

/-! # A compatible family with one large exceptional radius

The ordinary centers are spikes at time `X`; the exceptional center is
the bottom vertex. Explicit unit-step paths give the required distances
without losing the extra step of the general upper bound.
-/

namespace HellyGap.Many

variable {k : ℕ}

/-- The path from the bottom to spike `i` keeps all other coordinates
`k` steps lower, truncated at zero. -/
private def ray (i : Fin (N k)) (t : ℕ) (ht : t ≤ X k) : Vertex k where
  t := t
  x u := if u = i then t else t-k
  time := ht.trans (by unfold X T; omega)
  space u := by split <;> omega
  budget := by
    calc
      _ ≤ ∑ u : Fin (N k), (φ k (t-k) + if u = i then k * 2^t else 0) := by
        apply Finset.sum_le_sum
        intro u _
        by_cases eq : u = i
        · simp only [ite_eq_left eq]
          exact (φ_le _ _).trans (Nat.le_add_left _ _)
        · simp [eq]
      _ = N k * φ k (t-k) + k * 2^t := by rw [Finset.sum_add_distrib]; simp
      _ ≤ k * 2^t + k * 2^t := Nat.add_le_add_right (baseline _ _) _
      _ ≤ A k t := by
        rw [← Nat.add_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by unfold M; omega)

private def spike (i : Fin (N k)) : Vertex k := ray i (X k) le_rfl

private theorem spike_x (i u : Fin (N k)) :
    (spike i).x u = if u = i then X k else L k := by
  simp [spike, ray, X]

private theorem bottom_spike (i : Fin (N k)) :
    (graph k).dist (bottom k) (spike i) ≤ X k := by
  let f (s : ℕ) := ray i (min s (X k)) (min_le_right _ _)
  have step (s : ℕ) (_ : s < X k) : Near (f s) (f (s+1)) 1 := by
    constructor
    · simp only [f, ray]; omega
    · simp only [f, ray]; omega
    · intro u; simp only [f, ray]; split <;> omega
    · intro u; simp only [f, ray]; split <;> omega
  have first : f 0 = bottom k := by
    apply Vertex.ext
    · simp [f, ray, bottom]
    · funext u; simp [f, ray, bottom]
  have last : f (X k) = spike i := by simp [f, spike]
  obtain ⟨w,hw⟩ := walk_of_moves f (X k) step
  rw [← first, ← last]
  exact (SimpleGraph.dist_le w).trans hw

private def bridgeX (i j : Fin (N k)) (s : ℕ) (u : Fin (N k)) :=
  L k + max (if u = i then k - s else 0) (if u = j then min s k else 0)

private theorem bridgeX_le (i j : Fin (N k)) (s : ℕ) (u : Fin (N k)) :
    bridgeX i j s u ≤ X k := by
  unfold bridgeX X
  split <;> split <;> omega

/-- Slide between two spikes at the same time, allowing only their two
distinguished coordinates to exceed the baseline. -/
private def bridge (i j : Fin (N k)) (s : ℕ) : Vertex k where
  t := X k
  x := bridgeX i j s
  time := by unfold X T; omega
  space := bridgeX_le _ _ _
  budget := by
    have eq : N k * (k * 2^(L k)) = k * 2^(X k) := by
      rw [Nat.mul_left_comm, X, Nat.pow_add, Nat.mul_comm (2^(L k))]
      rfl
    calc
      _ ≤ ∑ u : Fin (N k), (k * 2^(L k) + (if u = i then k * 2^(X k) else 0)
          + (if u = j then k * 2^(X k) else 0)) := by
        apply Finset.sum_le_sum
        intro u _
        have h := (φ_mono k (bridgeX_le i j s u)).trans (φ_le k _)
        by_cases hi : u = i
        · rw [ite_eq_left hi]; omega
        by_cases hj : u = j
        · rw [ite_eq_left hj]; omega
        · simpa [bridgeX, hi, hj] using φ_le k (L k)
      _ = N k * (k * 2^(L k)) + k * 2^(X k) + k * 2^(X k) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp
      _ = A k (X k) := by
        have key : T k - X k = k := by unfold T X; omega
        rw [eq, A, M, key, Nat.two_mul, Nat.mul_comm (2^(X k)), Nat.add_mul, Nat.add_mul]

private theorem bridge_step (i j : Fin (N k)) (s : ℕ) :
    Near (bridge i j s) (bridge i j (s+1)) 1 := by
  constructor
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · intro u; simp only [bridge, bridgeX]; split <;> split <;> omega
  · intro u; simp only [bridge, bridgeX]; split <;> split <;> omega

private theorem spike_spike (i j : Fin (N k)) :
    (graph k).dist (spike i) (spike j) ≤ k := by
  have first : bridge i j 0 = spike i := by
    apply Vertex.ext
    · rfl
    · funext u
      rw [spike_x]
      by_cases eq : u = i <;> simp [eq, bridge, bridgeX, X]
  have last : bridge i j k = spike j := by
    apply Vertex.ext
    · rfl
    · funext u
      rw [spike_x]
      by_cases eq : u = j <;> simp [eq, bridge, bridgeX, X]
  obtain ⟨w,hw⟩ := walk_of_moves (bridge i j) k (fun s _ => bridge_step _ _ s)
  rw [← first, ← last]
  exact (SimpleGraph.dist_le w).trans hw

private theorem margin (hk : 2 ≤ k) : 2^(L k) * (3*k + 1) < 2 * φ k (L k+1) := by
  have big : 8 ≤ 2^(L k) := by
    have hN : 4 ≤ N k := pow_mono hk
    have hL : 3 ≤ L k := (show 3 ≤ 2 * 4 by decide).trans (Nat.mul_le_mul hk hN)
    exact pow_mono hL
  have a := Nat.mul_le_mul_right (2^(L k)) hk
  have b := Nat.mul_le_mul_left k big
  rw [Nat.mul_comm, Nat.add_mul, Nat.mul_assoc 3, Nat.one_mul, φ,
    Nat.pow_succ, Nat.mul_sub_left_distrib, ← Nat.mul_assoc k, Nat.mul_one]
  omega

/-- Once all space coordinates exceed `L`, even the budget at time
`X-1` is too small. -/
private theorem obstruction (hk : 2 ≤ k) : A k (X k - 1) < N k * φ k (L k+1) := by
  have key : (X k - 1).succ = X k := by unfold X; omega
  have coeff : M k (X k - 1) = 3*k + 1 := by unfold M X T; omega
  have split : 2^(X k) = N k * 2^(L k) := by
    rw [X, Nat.pow_add, Nat.mul_comm]
    rfl
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  rw [A, coeff, ← Nat.mul_assoc, Nat.mul_comm 2 (2^(X k - 1)), ← Nat.pow_succ,
    key, split, Nat.mul_assoc, Nat.mul_left_comm 2]
  exact Nat.mul_lt_mul_of_pos_left (margin hk) (pow_pos k)

/-- There are `2^k` ordinary balls of radius `k/2` and one ball of
radius `L+k/2`. Every common solution requires error at least `k/2`. -/
theorem hard (hk : 2 ≤ k) (he : Even k) :
    ∃ (x : Fin (N k) → Vertex k) (z : Vertex k),
      (∀ i j, (graph k).dist (x i) (x j) ≤ k/2 + k/2) ∧
      (∀ i, (graph k).dist (x i) z ≤ k/2 + (L k + k/2)) ∧
      ∀ h y, (∀ i, (graph k).dist (x i) y ≤ k/2 + h) →
        (graph k).dist z y ≤ L k + k/2 + h → k/2 ≤ h := by
  obtain ⟨m,hm⟩ := he
  refine ⟨spike, bottom k, ?_, ?_, ?_⟩
  · exact fun i j => (spike_spike i j).trans (by omega)
  · intro i
    rw [SimpleGraph.dist_comm]
    exact (bottom_spike i).trans (by unfold X; omega)
  · intro h y ordinary exceptional
    by_contra small
    have time : y.t ≤ X k - 1 := by
      have ht := (near_of_dist hk exceptional).time'
      change y.t ≤ 0 + (L k + k/2 + h) at ht
      unfold X
      omega
    have space (i : Fin (N k)) : L k + 1 ≤ y.x i := by
      have hx := (near_of_dist hk (ordinary i)).space i
      rw [spike_x, ite_eq_left rfl, X] at hx
      omega
    apply (obstruction hk).not_ge
    calc
      _ = ∑ _ : Fin (N k), φ k (L k+1) := by simp
      _ ≤ ∑ i, φ k (y.x i) := Finset.sum_le_sum fun i _ => φ_mono k (space i)
      _ ≤ A k y.t := y.budget
      _ ≤ A k (X k - 1) := A_mono hk time

end HellyGap.Many
