import HellyGap.Exceptional

/-! # Locating approximate centers

The distance bound on approximate centers is equivalent to the
one-exception test, with exactly the same parameter.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {h : ℕ}

/-- The least integer common radius for pairwise intersection. -/
noncomputable def halfDiameter (G : SimpleGraph V) (x : I → V) : ℕ :=
  sInf {d | ∀ i j, G.dist (x i) (x j) ≤ d + d}

/-- Eccentricity of `z` relative to the given centers. -/
noncomputable def eccentricity (G : SimpleGraph V) (x : I → V) (z : V) : ℕ :=
  sInf {d | ∀ i, G.dist (x i) z ≤ d}

/-- Each vertex lies close to a center achieving half the diameter
up to the allowed error. -/
def CenterCriterion (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ {I : Type} [Nonempty I] (x : I → V) (z : V),
    ∃ y, (∀ i, G.dist (x i) y ≤ halfDiameter G x + h) ∧
      G.dist z y ≤ eccentricity G x z - halfDiameter G x + h

variable [Finite V]

theorem halfDiameter_spec (hg : G.Connected) (x : I → V) :
    ∀ i j, G.dist (x i) (x j) ≤ halfDiameter G x + halfDiameter G x := by
  apply Nat.sInf_mem (s := {d | ∀ i j, G.dist (x i) (x j) ≤ d+d})
  exact ⟨Nat.card V, fun i j => (dist_lt_order hg _ _).le.trans (Nat.le_add_right _ _)⟩

theorem eccentricity_spec (hg : G.Connected) (x : I → V) (z : V) :
    ∀ i, G.dist (x i) z ≤ eccentricity G x z :=
  Nat.sInf_mem (s := {d | ∀ i, G.dist (x i) z ≤ d})
    ⟨Nat.card V, fun i => (dist_lt_order hg (x i) z).le⟩

theorem center_iff_exception (hg : G.Connected) : CenterCriterion G h ↔ OneException G h := by
  constructor
  · intro test a b I x z hxx hxz
    by_cases hi : Nonempty I
    · obtain ⟨y, hy, hzy⟩ := test x z
      have hb : halfDiameter G x ≤ b :=
        Nat.sInf_le (s := {d | ∀ i j, G.dist (x i) (x j) ≤ d+d}) hxx
      have ha : eccentricity G x z ≤ b+a :=
        Nat.sInf_le (s := {d | ∀ i, G.dist (x i) z ≤ d}) hxz
      obtain ⟨u, hzu, hyu⟩ := split_distance hg (p := z) (q := y)
        (a := a+h) (b := b-halfDiameter G x) (by omega)
      exact ⟨u, fun i => (hg.dist_triangle.trans (Nat.add_le_add (hy i) hyu)).trans
        (by omega), hzu⟩
    · exact ⟨z, fun i => (hi ⟨i⟩).elim, by simp⟩
  · intro test I _ x z
    exact test _ _ x z (halfDiameter_spec hg x)
      (fun i => (eccentricity_spec hg x z i).trans (by omega))

/-- Corollary 2.4 in the form of a uniform error bound. -/
theorem center_criterion_bound (hg : G.Connected) (test : CenterCriterion G h) :
    hellyGap G ≤ 5*h :=
  hellyGap_le (one_exception hg ((center_iff_exception hg).mp test))

end HellyGap
