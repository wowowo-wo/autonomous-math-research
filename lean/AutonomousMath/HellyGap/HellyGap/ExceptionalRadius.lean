import HellyGap.ExceptionalCenter

/-! # Vertex sets, radius and eccentricity

We prove the maximum formula for the equal-radius gap and the converse
estimate for the center inequality of Dragan and Guarnera.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {b h : ℕ}

/-- Least radius of a ball containing every listed vertex. -/
noncomputable def coveringRadius (G : SimpleGraph V) (x : I → V) : ℕ :=
  sInf {r | ∃ p, ∀ i, G.dist (x i) p ≤ r}

/-- The distance-to-centers inequality at the actual radius. -/
def RadiusCriterion (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ {I : Type} [Nonempty I] (x : I → V) (z : V),
    ∃ y, (∀ i, G.dist (x i) y ≤ coveringRadius G x + h) ∧
      G.dist z y ≤ eccentricity G x z - coveringRadius G x + h

/-- The differences in the radius formula as the vertex set varies. -/
def radiusDifferences (G : SimpleGraph V) : Set ℕ :=
  {n | ∃ S : Set V, S.Nonempty ∧
    n = coveringRadius G (fun p : S => p.val) - halfDiameter G (fun p : S => p.val)}

variable [Finite V]

theorem coveringRadius_spec (hg : G.Connected) (x : I → V) :
    ∃ p, ∀ i, G.dist (x i) p ≤ coveringRadius G x := by
  obtain ⟨p⟩ := hg.nonempty
  exact Nat.sInf_mem (s := {r | ∃ p, ∀ i, G.dist (x i) p ≤ r})
    ⟨Nat.card V, p, fun i => (dist_lt_order hg (x i) p).le⟩

theorem radius_bounds (hg : G.Connected) (eq : EqualRadius G b) (x : I → V) :
    halfDiameter G x ≤ coveringRadius G x ∧ coveringRadius G x ≤ halfDiameter G x + b := by
  obtain ⟨p, hp⟩ := coveringRadius_spec hg x
  constructor
  · apply Nat.sInf_le (s := {d | ∀ i j, G.dist (x i) (x j) ≤ d+d})
    intro i j
    have h := hp j
    rw [SimpleGraph.dist_comm] at h
    exact hg.dist_triangle.trans (Nat.add_le_add (hp i) h)
  exact Nat.sInf_le (s := {r | ∃ p, ∀ i, G.dist (x i) p ≤ r})
    (eq x _ (halfDiameter_spec hg x))

/-- In checking an upper bound on the equal-radius gap it is enough to
test the difference between radius and rounded half diameter on sets. -/
theorem equal_iff_radius_bound (hg : G.Connected) :
    EqualRadius G b ↔ ∀ n ∈ radiusDifferences G, n ≤ b := by
  constructor
  · rintro eq _ ⟨S, _, rfl⟩
    have high := (radius_bounds hg eq (fun p : S => p.val)).2
    omega
  intro bound I x r comp
  by_cases hi : Nonempty I
  · let S := Set.range x
    let f := fun p : S => p.val
    have high := bound _ ⟨S, Set.range_nonempty x, rfl⟩
    have half : halfDiameter G f ≤ r := by
      apply Nat.sInf_le (s := {d | ∀ p q, G.dist (f p) (f q) ≤ d+d})
      rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
      exact comp i j
    obtain ⟨p, hp⟩ := coveringRadius_spec hg f
    change coveringRadius G f - halfDiameter G f ≤ b at high
    exact ⟨p, fun i => (hp ⟨x i, i, rfl⟩).trans (by omega)⟩
  obtain ⟨p⟩ := hg.nonempty
  exact ⟨p, fun i => (hi ⟨i⟩).elim⟩

/-- The equal-radius gap is the maximum over nonempty vertex sets.
The maximum is attained even when the gap is zero. -/
theorem equal_gap_formula (hg : G.Connected) :
    IsGreatest (radiusDifferences G) (equalGap G) := by
  have up := (equal_iff_radius_bound hg).mp (equalGap_spec hg)
  refine ⟨?_, fun n hn => up n hn⟩
  by_contra missing
  have lower (n : ℕ) (hn : n ∈ radiusDifferences G) : n < equalGap G := by
    have ne : n ≠ equalGap G := fun e => missing (e ▸ hn)
    exact (up n hn).lt_of_ne ne
  obtain ⟨p⟩ := hg.nonempty
  have pos := lower _ ⟨{p}, ⟨p, rfl⟩, rfl⟩
  have bad : equalGap G ≤ equalGap G - 1 :=
    equalGap_le ((equal_iff_radius_bound hg).mpr (fun n hn => by have := lower n hn; omega))
  omega

/-- The one-exception test implies the inequality at the actual radius. -/
theorem radius_criterion_of_exception (hg : G.Connected) (H : OneException G h) :
    RadiusCriterion G h := by
  intro I _ x z
  have lo := (radius_bounds hg (OneException.equalRadius hg H) x).1
  exact H _ _ x z (fun i j => (halfDiameter_spec hg x i j).trans (Nat.add_le_add lo lo))
    (fun i => (eccentricity_spec hg x z i).trans (by omega))

/-- The converse using both the radius and location inequalities. -/
theorem radius_criterion_converse (hg : G.Connected) (eq : EqualRadius G b)
    (H : RadiusCriterion G h) : hellyGap G ≤ 5*(b+h) := by
  apply center_criterion_bound hg
  intro I _ x z
  obtain ⟨p, hp, hz⟩ := H x z
  have bounds := radius_bounds hg eq x
  exact ⟨p, fun i => (hp i).trans (by omega), hz.trans (by omega)⟩

end HellyGap
