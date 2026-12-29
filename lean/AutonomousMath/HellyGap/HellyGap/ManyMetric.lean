import HellyGap.ManyBudget

/-! # The unit-step graph and its distances

Between vertices at maximum-coordinate distance at most `d` we construct
a path of length at most `d+1`. The extra step ensures both endpoints
contribute at most half the permitted sum at each interior position.
-/

namespace HellyGap.Many

variable {k d e : ℕ}

/-- Distance at most `d` in the ambient box. -/
structure Near (p q : Vertex k) (d : ℕ) : Prop where
  time : p.t ≤ q.t + d
  time' : q.t ≤ p.t + d
  space : ∀ i, p.x i ≤ q.x i + d
  space' : ∀ i, q.x i ≤ p.x i + d

variable {p q v : Vertex k}

theorem Near.symm (h : Near p q d) : Near q p d := ⟨h.time', h.time, h.space', h.space⟩

theorem Near.trans (h : Near p v d) (g : Near v q e) : Near p q (d+e) := by
  have := h.time
  have := h.time'
  have := g.time
  have := g.time'
  constructor
  · omega
  · omega
  · intro i
    have := h.space i
    have := g.space i
    omega
  · intro i
    have := h.space' i
    have := g.space' i
    omega

def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj p q := p ≠ q ∧ Near p q 1
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem walk_near (w : (graph k).Walk p q) : Near p q w.length := by
  induction w with
  | nil => exact ⟨le_rfl, le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
  | cons edge w ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm]
    exact edge.2.trans ih

/-- A sequence of unit moves may have repeated entries. Omit such steps
when turning the sequence into a walk in the simple graph. -/
theorem walk_of_moves (f : ℕ → Vertex k) (n : ℕ)
    (step : ∀ s, s < n → Near (f s) (f (s+1)) 1) :
    ∃ w : (graph k).Walk (f 0) (f n), w.length ≤ n := by
  induction n generalizing f with
  | zero => exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (fun s => f (s+1)) (fun s hs => step (s+1) (by omega))
    change (graph k).Walk (f 1) (f (n+1)) at w
    by_cases eq : f 0 = f 1
    · rw [eq]
      exact ⟨w, hw.trans (Nat.le_succ _)⟩
    · have e : (graph k).Adj (f 0) (f 1) := ⟨eq, step 0 (Nat.succ_pos _)⟩
      exact ⟨.cons e w, by
        rw [SimpleGraph.Walk.length_cons]; exact Nat.succ_le_succ hw⟩

private def height (p q : Vertex k) (n s : ℕ) :=
  min (T k) (min (p.t+s) (q.t+(n-s)))

private def coord (p q : Vertex k) (n s : ℕ) (i : Fin (N k)) :=
  max (p.x i - s) (q.x i - (n-s))

private theorem coord_le (p q : Vertex k) (n s : ℕ) (i : Fin (N k)) :
    coord p q n s i ≤ X k := by
  have := p.space i
  have := q.space i
  unfold coord
  omega

private theorem start (h : Near p q d) :
    height p q (d+1) 0 = p.t ∧ coord p q (d+1) 0 = p.x := by
  constructor
  · have := p.time
    have := h.time
    unfold height
    omega
  · funext i
    have := h.space' i
    unfold coord
    omega

private theorem finish (h : Near p q d) {s : ℕ} (hs : d+1 ≤ s) :
    height p q (d+1) s = q.t ∧ coord p q (d+1) s = q.x := by
  constructor
  · have := q.time
    have := h.time'
    unfold height
    omega
  · funext i
    have := h.space i
    unfold coord
    omega

private theorem path_budget (hk : 2 ≤ k) (h : Near p q d) (s : ℕ) :
    ∑ i, φ k (coord p q (d+1) s i) ≤ A k (height p q (d+1) s) := by
  by_cases left : s = 0
  · rw [left, (start h).1, (start h).2]
    exact p.budget
  by_cases right : d+1 ≤ s
  · rw [(finish h right).1, (finish h right).2]
    exact q.budget
  by_cases cap : height p q (d+1) s = T k
  · rw [cap]
    exact full_budget (coord_le _ _ _ _)
  have ht := h.time
  have ht' := h.time'
  have hp := discounted hk p (s := 1) (r := s) (u := height p q (d+1) s)
    (by omega) (by unfold height at *; omega)
  have hq := discounted hk q (s := 1) (r := d+1-s) (u := height p q (d+1) s)
    (by omega) (by unfold height at *; omega)
  calc
    _ ≤ ∑ i, (φ k (p.x i - s) + φ k (q.x i - (d+1-s))) := by
      apply Finset.sum_le_sum
      intro i _
      unfold coord
      rcases le_total (p.x i - s) (q.x i - (d+1-s)) with h | h
      · rw [max_eq_right h]; exact Nat.le_add_left _ _
      · rw [max_eq_left h]; exact Nat.le_add_right _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib]; omega

private def route (hk : 2 ≤ k) (h : Near p q d) (s : ℕ) : Vertex k :=
  ⟨height p q (d+1) s, coord p q (d+1) s, min_le_left _ _, coord_le _ _ _ _,
    path_budget hk h s⟩

private theorem route_step (hk : 2 ≤ k) (h : Near p q d) (s : ℕ) :
    Near (route hk h s) (route hk h (s+1)) 1 := by
  constructor
  · simp only [route, height]; omega
  · simp only [route, height]; omega
  · intro i; simp only [route, coord]; omega
  · intro i; simp only [route, coord]; omega

private theorem short_walk (hk : 2 ≤ k) (h : Near p q d) :
    ∃ w : (graph k).Walk p q, w.length ≤ d+1 := by
  have first : route hk h 0 = p := Vertex.ext (start h).1 (start h).2
  have last : route hk h (d+1) = q :=
    Vertex.ext (finish h le_rfl).1 (finish h le_rfl).2
  have hw := walk_of_moves (route hk h) (d+1) (fun s _ => route_step hk h s)
  rwa [first, last] at hw

theorem connected (hk : 2 ≤ k) : (graph k).Connected := by
  constructor
  intro p q
  have h : Near p q (T k) := by
    have ht : X k ≤ T k := by unfold X T; omega
    exact ⟨p.time.trans (Nat.le_add_left _ _), q.time.trans (Nat.le_add_left _ _),
      fun i => ((p.space i).trans ht).trans (Nat.le_add_left _ _),
      fun i => ((q.space i).trans ht).trans (Nat.le_add_left _ _)⟩
  obtain ⟨w,_⟩ := short_walk hk h
  exact ⟨w⟩

theorem dist_le (hk : 2 ≤ k) (h : Near p q d) : (graph k).dist p q ≤ d+1 := by
  obtain ⟨w,hw⟩ := short_walk hk h
  exact (SimpleGraph.dist_le w).trans hw

theorem near_of_dist (hk : 2 ≤ k) (h : (graph k).dist p q ≤ d) : Near p q d := by
  obtain ⟨w,hw⟩ := (connected hk).exists_walk_length_eq_dist p q
  have hw' := hw.le.trans h
  have le (a b : ℕ) (ab : a ≤ b + w.length) : a ≤ b + d :=
    ab.trans (Nat.add_le_add_left hw' _)
  have g := walk_near w
  exact ⟨le _ _ g.time, le _ _ g.time', fun i => le _ _ (g.space i),
    fun i => le _ _ (g.space' i)⟩

end HellyGap.Many
