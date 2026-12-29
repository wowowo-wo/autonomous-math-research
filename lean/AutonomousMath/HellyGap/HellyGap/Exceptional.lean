import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # The one-exception test for the Helly gap

All radii and errors are natural numbers. Families may have arbitrary index
sets. Compatibility is the distance form of pairwise intersection, as shown
by `pairwise_intersection_iff`. We use a separate center for the exceptional
ball, so either orientation of its radius is allowed.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {a b c e h : ℕ}

/-- Error bound at a fixed ordinary radius `b` with one exceptional radius `a`. -/
def ExceptionalAt (G : SimpleGraph V) (a b h : ℕ) : Prop :=
  ∀ {I : Type} (x : I → V) (z : V),
    (∀ i j, G.dist (x i) (x j) ≤ b + b) →
    (∀ i, G.dist (x i) z ≤ b + a) →
    ∃ y, (∀ i, G.dist (x i) y ≤ b + h) ∧ G.dist z y ≤ a + h

/-- Test every compatible family having at most one exceptional radius. -/
def OneException (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ a b, ExceptionalAt G a b h

/-- Test only constant radii. -/
def EqualRadius (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ {I : Type} (x : I → V) (b : ℕ), (∀ i j, G.dist (x i) (x j) ≤ b + b) →
    ∃ y, ∀ i, G.dist (x i) y ≤ b + h

/-- Test arbitrary radii. -/
def AllRadii (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ {I : Type} (x : I → V) (r : I → ℕ), (∀ i j, G.dist (x i) (x j) ≤ r i + r j) →
    ∃ y, ∀ i, G.dist (x i) y ≤ r i + h

/-- Walk along a shortest path to split a distance between two balls. -/
theorem split_distance (hg : G.Connected) {p q : V} (hpq : G.dist p q ≤ a + b) :
    ∃ v, G.dist p v ≤ a ∧ G.dist q v ≤ b := by
  obtain ⟨w, hw⟩ := hg.exists_walk_length_eq_dist p q
  refine ⟨w.getVert a, ?_, ?_⟩
  · exact (SimpleGraph.dist_le (w.take a)).trans (by rw [w.take_length]; exact inf_le_left)
  · rw [SimpleGraph.dist_comm]
    exact (SimpleGraph.dist_le (w.drop a)).trans (by rw [w.drop_length, hw]; omega)

/-- Integer balls in a connected graph intersect pairwise iff compatible. -/
theorem pairwise_intersection_iff (hg : G.Connected) (x : I → V) (r : I → ℕ) :
    (∀ i j, ∃ v, G.dist (x i) v ≤ r i ∧ G.dist (x j) v ≤ r j) ↔
      (∀ i j, G.dist (x i) (x j) ≤ r i + r j) := by
  refine ⟨fun hit i j => ?_, fun h i j => split_distance hg (h i j)⟩
  obtain ⟨v, hi, hj⟩ := hit i j
  rw [SimpleGraph.dist_comm] at hj
  exact hg.dist_triangle.trans (Nat.add_le_add hi hj)

theorem AllRadii.oneException (H : AllRadii G h) : OneException G h := by
  intro a b I x z hxx hxz
  let p : Option I → V := fun i => Option.elim i z x
  let r : Option I → ℕ := fun i => Option.elim i a (fun _ => b)
  have comp : ∀ i j, G.dist (p i) (p j) ≤ r i + r j := by
    rintro (_|i) (_|j)
    · simp
    · rw [SimpleGraph.dist_comm, Nat.add_comm]; exact hxz j
    · exact hxz i
    · exact hxx i j
  obtain ⟨y, hy⟩ := H p r comp
  exact ⟨y, fun i => hy (some i), hy none⟩

theorem OneException.equalRadius (hg : G.Connected) (H : OneException G h) :
    EqualRadius G h := by
  intro I x b hxx
  by_cases hi : Nonempty I
  · obtain ⟨i⟩ := hi
    obtain ⟨y, hy, _⟩ := H b b x (x i) hxx (fun j => hxx j i)
    exact ⟨y, hy⟩
  · obtain ⟨y⟩ := hg.nonempty
    exact ⟨y, fun i => (hi ⟨i⟩).elim⟩

/-- A triple whose first two radii are equal. -/
theorem ExceptionalAt.triple (H : ExceptionalAt G a b h) {p q z : V}
    (hpq : G.dist p q ≤ b + b) (hpz : G.dist p z ≤ b + a)
    (hqz : G.dist q z ≤ b + a) :
    ∃ y, G.dist p y ≤ b + h ∧ G.dist q y ≤ b + h ∧ G.dist z y ≤ a + h := by
  let x : Bool → V := fun i => if i then p else q
  have comp : ∀ i j, G.dist (x i) (x j) ≤ b + b := by
    rintro (_|_) (_|_)
    · simp
    · rw [SimpleGraph.dist_comm]; exact hpq
    · exact hpq
    · simp
  obtain ⟨y, hy, hz⟩ := H x z comp (by rintro (_|_); exact hqz; exact hpz)
  exact ⟨y, hy true, hy false, hz⟩

/-- For triples in increasing order of radii two applications of the test
suffice. A point on a shortest path absorbs the difference `b - a`. -/
theorem triple_two_errors (hg : G.Connected) (H : OneException G h)
    {p q z : V} (hab : a ≤ b) (hbc : b ≤ c)
    (hpq : G.dist p q ≤ a + b) (hpz : G.dist p z ≤ a + c)
    (hqz : G.dist q z ≤ b + c) :
    ∃ y, G.dist p y ≤ a + 2*h ∧ G.dist q y ≤ b + 2*h ∧ G.dist z y ≤ c + 2*h := by
  have hqp := hpq
  rw [SimpleGraph.dist_comm] at hqp
  have hzp := hpz
  rw [SimpleGraph.dist_comm] at hzp
  by_cases small : c < b + h
  · obtain ⟨y, hq, hz, hp⟩ := ExceptionalAt.triple (@H a c) (p := q) (q := z) (z := p)
      (by omega) (by omega) (by omega)
    exact ⟨y, by omega, by omega, by omega⟩
  obtain ⟨v, hqv, hzv⟩ := split_distance (a := b-a) (b := c+a) hg
    (p := q) (q := z) (by omega)
  have hpv := hg.dist_triangle (u := p) (v := q) (w := v)
  rw [SimpleGraph.dist_comm] at hzv
  obtain ⟨u, hpu, hvu, hzu⟩ := ExceptionalAt.triple (@H (c-b-h) (a+b+h))
    (p := p) (q := v) (z := z) (by omega) (by omega) (by omega)
  have hqu := hg.dist_triangle (u := q) (v := v) (w := u)
  rw [SimpleGraph.dist_comm] at hpu
  obtain ⟨y, hqy, huy, hpy⟩ := ExceptionalAt.triple (@H (a+h) (b+h))
    (p := q) (q := u) (z := p) (by omega) (by omega) (by omega)
  have hzy := hg.dist_triangle (u := z) (v := u) (w := y)
  exact ⟨y, by omega, by omega, by omega⟩

/-- A center realizing the smallest integer error exists without any
finiteness assumption. Each given center attains at most its own radius. -/
theorem least_error (hg : G.Connected) (x : I → V) (r : I → ℕ)
    (comp : ∀ i j, G.dist (x i) (x j) ≤ r i + r j) :
    ∃ t w, (∀ i, G.dist (x i) w ≤ r i + t) ∧ (∀ i, t ≤ r i) ∧
      ∀ l, (∃ y, ∀ i, G.dist (x i) y ≤ r i + l) → t ≤ l := by
  classical
  have ex : ∃ t y, ∀ i, G.dist (x i) y ≤ r i + t := by
    by_cases hi : Nonempty I
    · obtain ⟨i⟩ := hi
      exact ⟨r i, x i, fun j => comp j i⟩
    · obtain ⟨y⟩ := hg.nonempty
      exact ⟨0, y, fun i => (hi ⟨i⟩).elim⟩
  obtain ⟨w, hw⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, w, hw, fun i => Nat.find_min' ex ⟨x i, fun j => comp j i⟩,
    fun _ h => Nat.find_min' ex h⟩

/-- Replace a family by one equal-radius family. For each index we use
all possible approximate solutions to that ball and the ball at `w`.
Thus two rows share a point without a symmetric choice of pair witnesses. -/
theorem reduce_to_equal (hg : G.Connected) (x : I → V) (r u : I → ℕ) (w : V)
    (t e h' h₀ : ℕ) (hu : ∀ i, r i ≤ u i + t)
    (triples : ∀ i j, ∃ p, G.dist w p ≤ t + e ∧ G.dist (x i) p ≤ r i + e ∧
      G.dist (x j) p ≤ r j + e)
    (rows : ∀ i, ExceptionalAt G (u i) (t + e) h') (equal : EqualRadius G h₀) :
    ∃ y, ∀ i, G.dist (x i) y ≤ u i + t + e + 2*h' + h₀ := by
  have center (i : I) : ∃ v, G.dist (x i) v ≤ u i + h' ∧
      ∀ p, G.dist w p ≤ t + e → G.dist (x i) p ≤ r i + e →
        G.dist p v ≤ t + e + h' := by
    let J := {p : V // G.dist w p ≤ t + e ∧ G.dist (x i) p ≤ r i + e}
    have diam (p q : J) : G.dist p.val q.val ≤ t + e + (t + e) := by
      apply (hg.dist_triangle (v := w)).trans
      rw [SimpleGraph.dist_comm (u := p.val)]
      exact Nat.add_le_add p.property.1 q.property.1
    have compat (p : J) : G.dist p.val (x i) ≤ t + e + u i := by
      rw [SimpleGraph.dist_comm]
      exact p.property.2.trans (by have := hu i; omega)
    obtain ⟨v, hv, hi⟩ := rows i (fun p : J => p.val) (x i) diam compat
    exact ⟨v, hi, fun p hp hip => hv ⟨p,hp,hip⟩⟩
  choose v hv hp using center
  have diam (i j : I) : G.dist (v i) (v j) ≤ t + e + h' + (t + e + h') := by
    obtain ⟨p, hw, hi, hj⟩ := triples i j
    apply (hg.dist_triangle (v := p)).trans
    rw [SimpleGraph.dist_comm (u := v i)]
    exact Nat.add_le_add (hp i p hw hi) (hp j p hw hj)
  obtain ⟨y, hy⟩ := equal v (t + e + h') diam
  refine ⟨y, fun i => ?_⟩
  exact (hg.dist_triangle.trans (Nat.add_le_add (hv i) (hy i))).trans (by omega)

/-- The integer graph case of Theorem 2.1. Both orientations of the
exceptional radius occur in the argument. -/
theorem one_exception (hg : G.Connected) (H : OneException G h) : AllRadii G (5*h) := by
  intro I x r comp
  obtain ⟨t, w, hw, ht, _⟩ := least_error hg x r comp
  have triples (i j : I) : ∃ p, G.dist w p ≤ t + 2*h ∧ G.dist (x i) p ≤ r i + 2*h ∧
      G.dist (x j) p ≤ r j + 2*h := by
    have near (i : I) : G.dist w (x i) ≤ t + r i := by
      rw [SimpleGraph.dist_comm, Nat.add_comm]
      exact hw i
    rcases le_total (r i) (r j) with ij | ji
    · exact triple_two_errors hg H (ht i) ij (near i) (near j) (comp i j)
    · obtain ⟨p, hp, hj, hi⟩ := triple_two_errors hg H (ht j) ji (near j) (near i) (comp j i)
      exact ⟨p, hp, hi, hj⟩
  obtain ⟨y, hy⟩ := reduce_to_equal hg x r (fun i => r i - t) w t (2*h) h h
    (by intro i; omega) triples (fun i => @H _ _) (OneException.equalRadius hg H)
  exact ⟨y, fun i => (hy i).trans (by have := ht i; omega)⟩

/-- Formulation with actual pairwise intersections at the input. -/
theorem one_exception_pairwise (hg : G.Connected) (H : OneException G h)
    (x : I → V) (r : I → ℕ)
    (hit : ∀ i j, ∃ v, G.dist (x i) v ≤ r i ∧ G.dist (x j) v ≤ r j) :
    ∃ y, ∀ i, G.dist (x i) y ≤ r i + 5*h :=
  one_exception hg H x r ((pairwise_intersection_iff hg x r).mp hit)

/-- The least error for all compatible families. -/
noncomputable def hellyGap (G : SimpleGraph V) : ℕ := sInf {h | AllRadii G h}

/-- The least error for the test allowing one exceptional radius. -/
noncomputable def exceptionalGap (G : SimpleGraph V) : ℕ := sInf {h | OneException G h}

/-- The least error for the equal-radius test. -/
noncomputable def equalGap (G : SimpleGraph V) : ℕ := sInf {h | EqualRadius G h}

theorem hellyGap_le (H : AllRadii G h) : hellyGap G ≤ h :=
  Nat.sInf_le (s := {l | AllRadii G l}) H

theorem exceptionalGap_le (H : OneException G h) : exceptionalGap G ≤ h :=
  Nat.sInf_le (s := {l | OneException G l}) H

theorem equalGap_le (H : EqualRadius G h) : equalGap G ≤ h :=
  Nat.sInf_le (s := {l | EqualRadius G l}) H

variable [Finite V]

theorem dist_lt_order (hg : G.Connected) (p q : V) : G.dist p q < Nat.card V := by
  obtain ⟨w, hw, he⟩ := hg.exists_path_of_dist p q
  rw [← he]
  exact hw.length_lt_natCard

theorem hellyGap_spec (hg : G.Connected) : AllRadii G (hellyGap G) := by
  apply Nat.sInf_mem (s := {h | AllRadii G h})
  obtain ⟨p⟩ := hg.nonempty
  refine ⟨Nat.card V, ?_⟩
  intro I x r _
  exact ⟨p, fun i => (dist_lt_order hg (x i) p).le.trans (Nat.le_add_left _ _)⟩

theorem exceptionalGap_spec (hg : G.Connected) : OneException G (exceptionalGap G) :=
  Nat.sInf_mem (s := {h | OneException G h}) ⟨_, AllRadii.oneException (hellyGap_spec hg)⟩

theorem equalGap_spec (hg : G.Connected) : EqualRadius G (equalGap G) :=
  Nat.sInf_mem (s := {h | EqualRadius G h}) ⟨_, OneException.equalRadius hg (exceptionalGap_spec hg)⟩

/-- In a finite connected graph, the one-exception test determines the
Helly gap to within a factor of five. -/
theorem helly_gap_bounds (hg : G.Connected) :
    exceptionalGap G ≤ hellyGap G ∧ hellyGap G ≤ 5 * exceptionalGap G :=
  ⟨exceptionalGap_le (AllRadii.oneException (hellyGap_spec hg)),
    hellyGap_le (one_exception hg (exceptionalGap_spec hg))⟩

end HellyGap
