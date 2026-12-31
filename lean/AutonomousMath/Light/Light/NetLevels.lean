import Light.NetPaths

namespace Light
open Set UniformSpace Filter
variable {X : Type*} [MetricSpace X]

/-- Each new vertex reaches some vertex of the preceding stage at the
cost of at most two parent edges. Halving of the mesh gives a 4d-net. -/
theorem net_levels (V : ℕ → Set X) (d : ℕ → ℝ)
    (reach : ∀ j, ∀ x ∈ V (j+1), ∃ y ∈ V j, dist x y ≤ 2 * d j)
    (shrink : ∀ j, 2 * d (j+1) ≤ d j)
    {i j : ℕ} (hij : i ≤ j) (x : X) (hx : x ∈ V j) :
    ∃ y ∈ V i, dist x y ≤ 4 * (d i - d j) := by
  induction j,hij using Nat.le_induction generalizing x with
  | base => exact ⟨x,hx,by simp⟩
  | succ j _ ih =>
    obtain ⟨z,hz,cost⟩ := reach j x hx
    obtain ⟨y,hy,prev⟩ := ih z hz
    exact ⟨y,hy,by linarith [dist_triangle x z y,shrink j]⟩

theorem net_levels_bound (V : ℕ → Set X) (d : ℕ → ℝ)
    (mono : Monotone V) (all : ∀ x : X, ∃ j, x ∈ V j)
    (reach : ∀ j, ∀ x ∈ V (j+1), ∃ y ∈ V j, dist x y ≤ 2 * d j)
    (shrink : ∀ j, 2 * d (j+1) ≤ d j) (pos : ∀ j, 0 < d j)
    (i : ℕ) (x : X) : ∃ y ∈ V i, dist x y ≤ 4 * d i := by
  obtain ⟨j,hx⟩ := all x
  obtain ⟨y,hy,hd⟩ := net_levels V d reach shrink (le_max_left i j) x
    (mono (le_max_right i j) hx)
  exact ⟨y,hy,by linarith [pos (max i j)]⟩

theorem net_levels_closed {S : Set X} {r : ℝ} (fin : S.Finite)
    (cover : ∀ x : X, ∃ y ∈ S, dist x y ≤ r) :
    ∀ x : Completion X, ∃ y ∈ S, dist x (y : Completion X) ≤ r := by
  intro x
  refine Completion.induction_on x ?_ ?_
  · have h : {a : Completion X | ∃ y ∈ S, dist a (y : Completion X) ≤ r} =
        ⋃ y ∈ S, Metric.closedBall (y : Completion X) r := by
      ext a
      rw [mem_ofPred_eq,mem_iUnion₂]
      exact ⟨fun ⟨y,hy,hd⟩ => ⟨y,hy,hd⟩,fun ⟨y,hy,hd⟩ => ⟨y,hy,hd⟩⟩
    rw [h]
    exact fin.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  intro u
  obtain ⟨y,hy,h⟩ := cover u
  exact ⟨y,hy,by rw [Completion.dist_eq];exact h⟩
end Light
