import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! # The one-exception test with real radii

For a finite family one can take the center of a smallest ball as the
initial point. For an infinite family one can approach the infimum of
the given radii, accounting for the arbitrarily small additional error.
-/

namespace HellyGap.RealRadii

variable {X I : Type} [PseudoMetricSpace X] {h a b c : ℝ}

/-- Test one exceptional ball together with an ordinary family indexed by `I`. -/
def Test (X : Type) [PseudoMetricSpace X] (h : ℝ) (I : Type) : Prop :=
  ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ (x : I → X) (z : X),
    (∀ i j, dist (x i) (x j) ≤ b+b) →
    (∀ i, dist (x i) z ≤ b+a) →
    ∃ y, (∀ i, dist (x i) y ≤ b+h) ∧ dist z y ≤ a+h

private theorem pair (H : Test X h Bool) {p q z : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pq : dist p q ≤ b+b) (pz : dist p z ≤ b+a) (qz : dist q z ≤ b+a) :
    ∃ y, dist p y ≤ b+h ∧ dist q y ≤ b+h ∧ dist z y ≤ a+h := by
  let x : Bool → X := fun t => if t then p else q
  have diam : ∀ i j, dist (x i) (x j) ≤ b+b := by
    rintro (_|_) (_|_)
    · rw [dist_self]; exact add_nonneg hb hb
    · rw [dist_comm]; exact pq
    · exact pq
    · rw [dist_self]; exact add_nonneg hb hb
  obtain ⟨y, hy, hz⟩ := H a b ha hb x z diam (by rintro (_|_); exact qz; exact pz)
  exact ⟨y, hy true, hy false, hz⟩

/-- Lemma 2.2 in the absence of a shortest-path hypothesis. -/
theorem triple (hh : 0 ≤ h) (H : Test X h Bool) {p q z : X}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (pq : dist p q ≤ a+b) (pz : dist p z ≤ a+c) (qz : dist q z ≤ b+c) :
    ∃ y, dist p y ≤ a+3*h ∧ dist q y ≤ b+3*h ∧ dist z y ≤ c+3*h := by
  have qp := pq
  have zp := pz
  rw [dist_comm] at qp zp
  by_cases small : c < b+h
  · obtain ⟨y, qy, zy, py⟩ := pair H (p := q) (q := z) (z := p) ha
      (ha.trans (hab.trans hbc)) (by linarith) (by linarith) (by linarith)
    exact ⟨y, by linarith, by linarith, by linarith⟩
  obtain ⟨v, qv, _, zv⟩ := pair H (p := q) (q := q) (z := z)
    (a := c+a) (b := b-a) (by linarith) (by linarith)
    (by rw [dist_self]; linarith) (by linarith) (by linarith)
  have pv := dist_triangle p q v
  rw [dist_comm] at zv
  obtain ⟨u, pu, vu, zu⟩ := pair H (p := p) (q := v) (z := z)
    (a := c-b-h) (b := a+b+2*h) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have qu := dist_triangle q v u
  rw [dist_comm] at pu
  obtain ⟨y, qy, uy, py⟩ := pair H (p := q) (q := u) (z := p)
    (a := a+h) (b := b+2*h) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  exact ⟨y, by linarith, by linarith, by linarith [dist_triangle z u y]⟩

/-- Start with any lower bound `t` on the radii and one index coming
within `δ` of that bound. Both orderings of each pair are included in
the corresponding row, preserving finiteness even for an infinite space. -/
private theorem from_near_minimum (hh : 0 ≤ h)
    (two : Test X h Bool) (row : Test X h (Bool × I)) (last : Test X h I)
    (x : I → X) (r : I → ℝ) (comp : ∀ i j, dist (x i) (x j) ≤ r i+r j)
    (t δ : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ δ) (lo : ∀ i, t ≤ r i)
    (k : I) (small : r k ≤ t+δ) :
    ∃ y, ∀ i, dist (x i) y ≤ r i + (6*h+δ) := by
  have near (i : I) : dist (x k) (x i) ≤ t+(r i+δ) := by linarith [comp k i]
  have triples (i j : I) : ∃ p, dist (x k) p ≤ t+3*h ∧ dist (x i) p ≤ r i+δ+3*h ∧
      dist (x j) p ≤ r j+δ+3*h := by
    rcases le_total (r i) (r j) with ij | ji
    · exact triple hh two ht (by linarith [lo i]) (by linarith) (near i) (near j)
        (by linarith [comp i j])
    · obtain ⟨p, hp, hj, hi⟩ := triple hh two (b := r j+δ) (c := r i+δ)
        ht (by linarith [lo j]) (by linarith) (near j) (near i) (by linarith [comp j i])
      exact ⟨p, hp, hi, hj⟩
  choose p hp hi hj using triples
  let R := t+δ+3*h
  let f (i : I) (j : Bool × I) := if j.1 then p i j.2 else p j.2 i
  have aux (i : I) (j : Bool × I) :
      dist (x k) (f i j) ≤ R ∧ dist (x i) (f i j) ≤ R+(r i-t) := by
    unfold f R
    split
    · exact ⟨by linarith [hp i j.2], by linarith [hi i j.2]⟩
    · exact ⟨by linarith [hp j.2 i], by linarith [hj j.2 i]⟩
  have rows (i : I) : ∃ y, (∀ j, dist (f i j) y ≤ R+h) ∧ dist (x i) y ≤ r i-t+h := by
    apply row (r i-t) R (sub_nonneg.mpr (lo i)) (by unfold R; linarith)
    · intro j l
      exact (dist_triangle_left _ _ (x k)).trans (add_le_add (aux i j).1 (aux i l).1)
    · intro j
      rw [dist_comm]
      exact (aux i j).2
  choose v hv vx using rows
  have diam (i j : I) : dist (v i) (v j) ≤ R+h+(R+h) := by
    exact (dist_triangle_left _ _ (p i j)).trans (add_le_add (hv i (true,j)) (hv j (false,i)))
  have pos : 0 ≤ R+h := by unfold R; linarith
  obtain ⟨y, hy, _⟩ := last _ _ pos pos v (v k) diam (fun i => diam i k)
  refine ⟨y, fun i => ?_⟩
  exact ((dist_triangle _ _ _).trans (add_le_add (vx i) (hy i))).trans (by unfold R; linarith)

/-- For finite families the factor six is achieved as an upper bound
without any limiting argument. -/
theorem finite (hh : 0 ≤ h) (H : ∀ (J : Type), [Finite J] → Test X h J)
    [Finite I] [Nonempty I] (x : I → X) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (comp : ∀ i j, dist (x i) (x j) ≤ r i+r j) :
    ∃ y, ∀ i, dist (x i) y ≤ r i + 6*h := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨k, _, low⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  simpa only [add_zero] using from_near_minimum hh (H Bool) (H (Bool × I)) (H I)
    x r comp (r k) 0 (hr k) le_rfl (fun i => low i (Finset.mem_univ i)) k (by simp)

/-- Theorem 2.1 for arbitrary nonempty compatible families of real radii. -/
theorem arbitrary (hh : 0 ≤ h) (H : ∀ J : Type, Test X h J)
    [Nonempty I] (x : I → X) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (comp : ∀ i j, dist (x i) (x j) ≤ r i+r j) (e : ℝ) (he : 6*h < e) :
    ∃ y, ∀ i, dist (x i) y ≤ r i + e := by
  let t := sInf (Set.range r)
  have nonempty := Set.range_nonempty r
  have low : 0 ∈ lowerBounds (Set.range r) := by rintro _ ⟨i, rfl⟩; exact hr i
  have ht : 0 ≤ t := le_csInf nonempty low
  have lo (i : I) : t ≤ r i := csInf_le ⟨0, low⟩ (Set.mem_range_self i)
  obtain ⟨_, ⟨k,rfl⟩, hk⟩ := exists_lt_of_csInf_lt nonempty
    (show t < t + (e-6*h) from lt_add_of_pos_right _ (sub_pos.mpr he))
  obtain ⟨y, hy⟩ := from_near_minimum hh (H Bool) (H (Bool × I)) (H I) x r comp t
    (e-6*h) ht (sub_nonneg.mpr he.le) lo k hk.le
  exact ⟨y, fun i => (hy i).trans (by linarith)⟩

end HellyGap.RealRadii
