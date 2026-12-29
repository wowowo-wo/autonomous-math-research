import HellyGap.ExceptionalZero
import HellyGap.ExceptionalRatio
import HellyGap.ExceptionalPacking
import HellyGap.ExceptionalDegree
import HellyGap.ExceptionalCount
import HellyGap.ExceptionalRadius

/-! # Comparing the four graph parameters

Here the bounds are given directly in terms of the minima, including
the degenerate case of a vanishing equal-radius error.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {a b h T J : ℕ}

/-- Least uniform enlargement for triples of arbitrary radii. -/
noncomputable def tripleGap (G : SimpleGraph V) : ℕ := sInf {t | ThreeBalls G t}

theorem tripleGap_le (H : ThreeBalls G T) : tripleGap G ≤ T :=
  Nat.sInf_le (s := {t | ThreeBalls G t}) H

theorem AllRadii.triples (H : AllRadii G h) : ThreeBalls G h := by
  intro x y z a b c xy xz yz
  let p : Option Bool → V := fun i => i.elim z (fun j => if j then x else y)
  let r : Option Bool → ℕ := fun i => i.elim c (fun j => if j then a else b)
  have comp : ∀ i j, G.dist (p i) (p j) ≤ r i + r j := by
    rintro (_|(_|_)) (_|(_|_))
    · simp
    · rw [SimpleGraph.dist_comm, Nat.add_comm]; exact yz
    · rw [SimpleGraph.dist_comm, Nat.add_comm]; exact xz
    · exact yz
    · simp
    · rw [SimpleGraph.dist_comm, Nat.add_comm]; exact xy
    · exact xz
    · exact xy
    · simp
  obtain ⟨u, hu⟩ := H p r comp
  exact ⟨u, hu (some true), hu (some false), hu none⟩

theorem OneException.triples (hg : G.Connected) (H : OneException G h) :
    ThreeBalls G (2*h) := by
  intro x y z a b c xy xz yz
  have flip {x y : V} {a b : ℕ} (h : G.dist x y ≤ a+b) : G.dist y x ≤ b+a := by
    rw [SimpleGraph.dist_comm, Nat.add_comm]
    exact h
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · exact triple_two_errors hg H ab bc xy xz yz
    rcases le_total a c with ac | ca
    · obtain ⟨u, ux, uz, uy⟩ := triple_two_errors hg H ac cb xz xy (flip yz)
      exact ⟨u, ux, uy, uz⟩
    obtain ⟨u, uz, ux, uy⟩ := triple_two_errors hg H ca ab (flip xz) (flip yz) xy
    exact ⟨u, ux, uy, uz⟩
  rcases le_total a c with ac | ca
  · obtain ⟨u, uy, ux, uz⟩ := triple_two_errors hg H ba ac (flip xy) yz xz
    exact ⟨u, ux, uy, uz⟩
  rcases le_total b c with bc | cb
  · obtain ⟨u, uy, uz, ux⟩ := triple_two_errors hg H bc ca yz (flip xy) (flip xz)
    exact ⟨u, ux, uy, uz⟩
  obtain ⟨u, uz, uy, ux⟩ := triple_two_errors hg H cb ba (flip yz) (flip xz) (flip xy)
  exact ⟨u, ux, uy, uz⟩

/-- The one-exception reduction with separate costs for its three tests. -/
theorem separate_errors (hg : G.Connected) (tr : ThreeBalls G T)
    (exc : OneException G h) (eq : EqualRadius G J) : AllRadii G (T+2*h+J) := by
  intro I x r comp
  obtain ⟨t, w, hw, lo, _⟩ := least_error hg x r comp
  have near (i : I) : G.dist w (x i) ≤ t+r i := by
    rw [SimpleGraph.dist_comm, Nat.add_comm]
    exact hw i
  obtain ⟨p, hp⟩ := reduce_to_equal hg x r (fun i => r i - t) w t T h J
    (fun i => by omega)
    (fun i j => tr w (x i) (x j) t (r i) (r j) (near i) (near j) (comp i j))
    (fun _ => @exc _ _) eq
  exact ⟨p, fun i => (hp i).trans (by have := lo i; omega)⟩

variable [Finite V]

theorem tripleGap_spec (hg : G.Connected) : ThreeBalls G (tripleGap G) :=
  Nat.sInf_mem (s := {t | ThreeBalls G t}) ⟨_, AllRadii.triples (hellyGap_spec hg)⟩

theorem equal_gap_le_iff (hg : G.Connected) : equalGap G ≤ a ↔ EqualRadius G a := by
  refine ⟨?_, equalGap_le⟩
  intro le I x b comp
  obtain ⟨p, hp⟩ := equalGap_spec hg x b comp
  exact ⟨p, fun i => (hp i).trans (Nat.add_le_add_left le _)⟩

theorem triple_gap_le_iff (hg : G.Connected) : tripleGap G ≤ a ↔ ThreeBalls G a := by
  refine ⟨?_, tripleGap_le⟩
  intro le x y z a b c xy xz yz
  obtain ⟨p, hx, hy, hz⟩ := tripleGap_spec hg x y z a b c xy xz yz
  exact ⟨p, hx.trans (Nat.add_le_add_left le _), hy.trans (Nat.add_le_add_left le _),
    hz.trans (Nat.add_le_add_left le _)⟩

theorem four_gaps (hg : G.Connected) :
    equalGap G ≤ exceptionalGap G ∧ exceptionalGap G ≤ hellyGap G ∧
    tripleGap G ≤ min (hellyGap G) (2*exceptionalGap G) ∧
    hellyGap G ≤ tripleGap G + 2*exceptionalGap G + equalGap G :=
  ⟨equalGap_le (OneException.equalRadius hg (exceptionalGap_spec hg)),
    (helly_gap_bounds hg).1,
    le_min (tripleGap_le (AllRadii.triples (hellyGap_spec hg)))
      (tripleGap_le (OneException.triples hg (exceptionalGap_spec hg))),
    hellyGap_le (separate_errors hg (tripleGap_spec hg) (exceptionalGap_spec hg)
      (equalGap_spec hg))⟩

/-- The elementary cutoff at half the diameter. -/
theorem helly_gap_half_diameter (hg : G.Connected) : hellyGap G ≤ G.diam / 2 := by
  have := hg.nonempty
  have diam (p q : V) : G.dist p q ≤ G.diam :=
    SimpleGraph.dist_le_diam ((SimpleGraph.connected_iff_ediam_ne_top).mp hg)
  apply hellyGap_le
  intro I x r comp
  by_cases tiny : ∃ i, r i ≤ G.diam/2
  · obtain ⟨i, hi⟩ := tiny
    exact ⟨x i, fun j => (comp j i).trans (by omega)⟩
  obtain ⟨p⟩ := hg.nonempty
  exact ⟨p, fun i => (diam _ _).trans (by
    have hi := Nat.lt_of_not_ge (fun h => tiny ⟨i,h⟩)
    omega)⟩

/-- Diameter bound with the actual equal-radius gap as prefactor.
It vanishes, as it should, when the equal-radius test is exact. -/
theorem helly_gap_log (hg : G.Connected) :
    hellyGap G ≤ min (G.diam/2)
      ((168*doublings (equalGap G) G.diam + 280)*equalGap G) := by
  refine le_min (helly_gap_half_diameter hg) ?_
  by_cases zero : equalGap G = 0
  · rw [(helly_gap_zero_iff hg).mpr zero]
    exact Nat.zero_le _
  have high := (helly_gap_diameter hg (equalGap_spec hg)).trans (min_le_right _ _)
  have bound := high.trans (Nat.mul_le_mul_left _ (by omega : equalGap G + 1 ≤ 2*equalGap G))
  rw [← Nat.mul_assoc, Nat.add_mul, Nat.mul_right_comm 84] at bound
  exact bound

/-- Size bound in terms of the actual maximum of the two test errors. -/
theorem helly_gap_size (hg : G.Connected) :
    let s := max (tripleGap G) (equalGap G)
    hellyGap G ≤ (9*Nat.clog 2 (Nat.clog 2 (Nat.card V / s))+17)*s := by
  intro s
  by_cases pos : 0 < s
  · exact helly_gap_double_log hg pos ((triple_gap_le_iff hg).mp (le_max_left _ _))
      ((equal_gap_le_iff hg).mp (le_max_right _ _))
  have zero : equalGap G = 0 := by unfold s at pos; omega
  rw [(helly_gap_zero_iff hg).mpr zero]
  exact Nat.zero_le _

/-- Use any vertex to obtain a bound even when the target scale is
larger than the entire graph. -/
theorem helly_gap_order_pred (hg : G.Connected) : hellyGap G ≤ Nat.card V - 1 := by
  apply hellyGap_le
  intro I x r _
  obtain ⟨p⟩ := hg.nonempty
  exact ⟨p, fun i => by have := dist_lt_order hg (x i) p; omega⟩

/-- The two regimes in the order bound, including `Nat.card V < a`. -/
theorem helly_gap_size_cutoff (hg : G.Connected) (ha : 0 < a)
    (tr : tripleGap G ≤ a) (eq : equalGap G ≤ a) :
    hellyGap G ≤ min (Nat.card V - 1)
      ((9*Nat.clog 2 (Nat.clog 2 (Nat.card V / a))+17)*a) :=
  le_min (helly_gap_order_pred hg) (helly_gap_double_log hg ha
    ((triple_gap_le_iff hg).mp tr) ((equal_gap_le_iff hg).mp eq))

end HellyGap
