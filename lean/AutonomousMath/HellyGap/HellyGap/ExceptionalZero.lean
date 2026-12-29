import HellyGap.ExceptionalUnit

/-! # Recovering the exact Helly property

We prove the equal-radius characterization of Dragan, Ducoffe and
Guarnera for arbitrary indexed families on connected graphs. After
their unit-ball step, we give a direct induction on the radii of a
triple that includes one unit ball. This avoids invoking any separate
characterization of Helly graphs. The reduction to equal radii then
lowers a positive integer error by one.
-/

namespace HellyGap
variable {V : Type} {G : SimpleGraph V} {a b : ℕ}

/-- The three-ball test with one unit ball. -/
def UnitTriple (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ (w x y : V), G.dist w x ≤ 1+a → G.dist w y ≤ 1+b → G.dist x y ≤ a+b →
    ∃ u, G.dist w u ≤ 1 ∧ G.dist x u ≤ a ∧ G.dist y u ≤ b

private theorem UnitTriple.swap (H : UnitTriple G a b) : UnitTriple G b a := by
  intro w x y hx hy hxy
  rw [SimpleGraph.dist_comm, Nat.add_comm] at hxy
  obtain ⟨u, hw, hy', hx'⟩ := H w y x hy hx hxy
  exact ⟨u, hw, hx', hy'⟩

/-- With two radii at least two, first find a point in their intersection
within distance `a+1` of the unit center. In the odd case the auxiliary
equal-radius test is run one step closer to the smaller center. -/
private theorem initial_intersection (hg : G.Connected) (H : EqualRadius G 0)
    (ha : 2 ≤ a) (hab : a ≤ b)
    (ih : ∀ p q, p+q < a+b → UnitTriple G p q)
    (w x y : V) (hx : G.dist w x ≤ 1+a) (hy : G.dist w y ≤ 1+b)
    (hxy : G.dist x y ≤ a+b) :
    ∃ v, G.dist w v ≤ a+1 ∧ G.dist x v ≤ a ∧ G.dist y v ≤ b := by
  by_cases same : a = b
  · obtain ⟨v, hw, hx', hy'⟩ := ExceptionalAt.triple (@EqualRadius.together _ _ _ H a)
      (p := w) (q := x) (z := y) (by omega) (by omega) (by omega)
    exact ⟨v, by omega, hx', by omega⟩
  let R := (a+b)/2
  let d := (a+b)%2
  have id : 2*R + d = a+b := by unfold R d; omega
  have small : d ≤ 1 := by unfold d; omega
  obtain ⟨y', hxy', hyy'⟩ := split_distance hg (a := R+R) (b := d)
    (p := x) (q := y) (by omega)
  obtain ⟨w', hww', hyw'⟩ := split_distance hg (a := 1) (b := b) hy
  rw [SimpleGraph.dist_comm] at hww' hyw'
  have wx := hg.dist_triangle (u := w') (v := w) (w := x)
  have wy := hg.dist_triangle (u := w') (v := y) (w := y')
  obtain ⟨c, hwc, hxc, hyc⟩ := ExceptionalAt.triple (@EqualRadius.together _ _ _ H R)
    (p := w') (q := x) (z := y') (by omega) (by omega) hxy'
  rw [SimpleGraph.dist_comm] at hww'
  have shrink (m : ℕ) (lo : a ≤ m) (hi : 2*m ≤ a+b)
      (p : V) (wp : G.dist w p ≤ m+1) (xp : G.dist x p ≤ m)
      (yp : G.dist y p + m ≤ a+b) :
      ∃ v, G.dist w v ≤ a+1 ∧ G.dist x v ≤ a ∧ G.dist y v ≤ b := by
    induction m generalizing p with
    | zero => omega
    | succ m step =>
      by_cases done : a = m+1
      · exact ⟨p, by omega, by omega, by omega⟩
      rw [SimpleGraph.dist_comm] at wp xp
      obtain ⟨q, pq, wq, xq⟩ := ih (m+1) m (by omega) p w x
        (by omega) (by omega) (by omega)
      have yq := hg.dist_triangle (u := y) (v := p) (w := q)
      exact step (by omega) (by omega) q wq xq (by omega)
  have wc := hg.dist_triangle (u := w) (v := w') (w := c)
  have yc := hg.dist_triangle (u := y) (v := y') (w := c)
  exact shrink R (by omega) (by omega) c (by omega) hxc (by omega)

/-- Move the first intersection toward `w`. At a point `v` within
`k+1` of `w`, use smaller triples to find two points within one of `v`
and within `max 2 k` of `w`. The unit-ball lemma gives a common
neighbor closer to `w` that stays in the intersection. -/
private theorem unit_sorted (hg : G.Connected) (H : EqualRadius G 0)
    (hab : a ≤ b) (ih : ∀ p q, p+q < a+b → UnitTriple G p q) :
    UnitTriple G a b := by
  intro w x y hx hy hxy
  by_cases zero : a = 0
  · subst a
    rw [SimpleGraph.dist_comm] at hxy
    exact ⟨x, hx, by simp, by omega⟩
  by_cases one : a = 1
  · subst a
    exact ExceptionalAt.triple (@unit_exception _ _ hg H b) hx hy hxy
  obtain ⟨v, hw, vx, vy⟩ := initial_intersection hg H (by omega) hab ih w x y hx hy hxy
  have descend (k : ℕ) (size : k ≤ a+1) (p : V) (wp : G.dist w p ≤ k)
      (xp : G.dist x p ≤ a) (yp : G.dist y p ≤ b) :
      ∃ u, G.dist w u ≤ 1 ∧ G.dist x u ≤ a ∧ G.dist y u ≤ b := by
    induction k generalizing p with
    | zero => exact ⟨p, by omega, xp, yp⟩
    | succ k step =>
      by_cases tiny : k = 0
      · exact ⟨p, by omega, xp, yp⟩
      let s := max 2 k
      have bounds : 2 ≤ s ∧ s ≤ a ∧ s ≤ k+1 := by unfold s; omega
      rw [SimpleGraph.dist_comm] at wp xp yp
      obtain ⟨q, pq, wq, xq⟩ := ih s (a-1) (by omega) p w x
        (by omega) (by omega) (by omega)
      obtain ⟨r, pr, wr, yr⟩ := ih s (b-1) (by omega) p w y
        (by omega) (by omega) (by omega)
      rw [SimpleGraph.dist_comm] at pq wq wr
      obtain ⟨u, qu, ru, wu⟩ := ExceptionalAt.triple (@unit_exception _ _ hg H (s-1))
        (p := q) (q := r) (z := w) (hg.dist_triangle.trans (Nat.add_le_add pq pr))
        (by omega) (by omega)
      have xu := hg.dist_triangle (u := x) (v := q) (w := u)
      have yu := hg.dist_triangle (u := y) (v := r) (w := u)
      exact step (by omega) u (by omega) (by omega) (by omega)
  exact descend (a+1) le_rfl v hw vx vy

/-- Exact equal-radius tests imply exact triples with a unit ball. -/
theorem unit_triple (hg : G.Connected) (H : EqualRadius G 0) (a b : ℕ) :
    UnitTriple G a b := by
  suffices aux : ∀ n a b, a+b = n → UnitTriple G a b from aux (a+b) a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn
    rcases le_total a b with ab | ba
    · exact unit_sorted hg H ab (fun p q pq => ih (p+q) (by omega) p q rfl)
    · exact (unit_sorted hg H ba (fun p q pq => ih (p+q) (by omega) p q rfl)).swap

/-- The exact equal-radius characterization, with arbitrary index types. -/
theorem equal_zero (hg : G.Connected) (H : EqualRadius G 0) : AllRadii G 0 := by
  intro I x r comp
  obtain ⟨t, w, hw, ht, least⟩ := least_error hg x r comp
  by_cases zero : t = 0
  · subst t
    exact ⟨w, hw⟩
  let s := fun i => r i + (t-1)
  have near (i : I) : G.dist w (x i) ≤ 1 + s i := by
    rw [SimpleGraph.dist_comm]
    exact (hw i).trans (by unfold s; omega)
  have triples (i j : I) := unit_triple hg H (s i) (s j) w (x i) (x j)
    (near i) (near j) ((comp i j).trans (by unfold s; omega))
  obtain ⟨y, hy⟩ := reduce_to_equal hg x s (fun i => s i - 1) w 1 0 0 0
    (by intro i; omega) triples (fun i => @unit_exception _ _ hg H _) H
  have bad := least (t-1) ⟨y, fun i => (hy i).trans (by have := ht i; unfold s; omega)⟩
  omega

theorem helly_gap_zero_iff [Finite V] (hg : G.Connected) :
    hellyGap G = 0 ↔ equalGap G = 0 := by
  constructor
  · intro h
    have spec : AllRadii G (hellyGap G) := hellyGap_spec hg
    rw [h] at spec
    exact Nat.eq_zero_of_le_zero (equalGap_le (OneException.equalRadius hg spec.oneException))
  · intro h
    have spec : EqualRadius G (equalGap G) := equalGap_spec hg
    rw [h] at spec
    exact Nat.eq_zero_of_le_zero (hellyGap_le (equal_zero hg spec))

end HellyGap
