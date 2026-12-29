import HellyGap.Exceptional

/-! # Exact equal-radius tests and unit balls

This is the unit-ball step in Dragan, Ducoffe and Guarnera,
*Fast deterministic algorithms for computing all eccentricities in
(hyperbolic) Helly graphs*, Theorem 1, implication (5) ⇒ (1)
in arXiv:2102.08349. We carry out the argument on all ordinary
centers together, with no restriction on their cardinality.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {a b h : ℕ}

/-- Allow one of the equal radii to be indexed separately. -/
theorem EqualRadius.together (H : EqualRadius G h) (b : ℕ) : ExceptionalAt G b b h := by
  intro I x z hxx hxz
  let f : Option I → V := fun i => Option.elim i z x
  have hd : ∀ i j, G.dist (f i) (f j) ≤ b + b := by
    rintro (_|i) (_|j)
    · simp
    · rw [SimpleGraph.dist_comm]; exact hxz j
    · exact hxz i
    · exact hxx i j
  obtain ⟨y, hy⟩ := H f b hd
  exact ⟨y, fun i => hy (some i), hy none⟩

/-- The short odd case. A radius-two test includes both the ordinary
centers and points one step from the exceptional center. -/
private theorem unit_two (hg : G.Connected) (H : EqualRadius G 0) :
    ExceptionalAt G 2 1 0 := by
  intro I x z hxx hxz
  have step (i : I) := split_distance (a := 2) (b := 1) hg
    (p := x i) (q := z) ((hxz i).trans (by decide))
  choose v hx hz using step
  let f : I ⊕ I → V := Sum.elim x v
  have cross (i j : I) : G.dist (x i) (v j) ≤ 2+2 :=
    hg.dist_triangle.trans (Nat.add_le_add (hxx i j) (hx j))
  have diam : ∀ i j, G.dist (f i) (f j) ≤ 2+2 := by
    rintro (i|i) (j|j)
    · exact (hxx i j).trans (by decide)
    · exact cross i j
    · rw [SimpleGraph.dist_comm]
      exact cross j i
    · have h := hz i
      rw [SimpleGraph.dist_comm] at h
      exact (hg.dist_triangle.trans (Nat.add_le_add h (hz j))).trans (by decide)
  obtain ⟨c, hc⟩ := H f 2 diam
  have move (i : I) : ∃ u, G.dist (x i) u ≤ 1 ∧ G.dist (v i) u ≤ 1 ∧ G.dist c u ≤ 1 :=
    ExceptionalAt.triple (@EqualRadius.together _ _ _ H 1) (hx i) (hc (.inl i)) (hc (.inr i))
  choose u hu hv hc' using move
  have du (i j : I) : G.dist (u i) (u j) ≤ 1+1 := by
    have h := hc' i
    rw [SimpleGraph.dist_comm] at h
    exact hg.dist_triangle.trans (Nat.add_le_add h (hc' j))
  have near (i : I) : G.dist (u i) z ≤ 1+1 := by
    rw [SimpleGraph.dist_comm]
    exact hg.dist_triangle.trans (Nat.add_le_add (hz i) (hv i))
  obtain ⟨p, hp, hz'⟩ := H.together 1 u z du near
  obtain ⟨y, hy, hpy⟩ := H.together 1 x p hxx
    (fun i => hg.dist_triangle.trans (Nat.add_le_add (hu i) (hp i)))
  exact ⟨y, hy, (hg.dist_triangle.trans (Nat.add_le_add hz' hpy)).trans (by decide)⟩

/-- The equal-radius test with no error solves the test with arbitrarily
many unit balls and one ball of any radius. -/
theorem unit_exception (hg : G.Connected) (H : EqualRadius G 0) (a : ℕ) :
    ExceptionalAt G a 1 0 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro I
    by_cases zero : a = 0
    · subst a
      intro x z _ hxz
      exact ⟨z, hxz, by simp⟩
    by_cases one : a = 1
    · subst a
      exact H.together 1
    by_cases two : a = 2
    · subst a
      exact unit_two hg H
    intro x z hxx hxz
    let d := (a+1)%2
    let R := (a+1)/2
    have id : 2*R + d = a+1 := by unfold R d; omega
    have small : d ≤ 1 := by unfold d; omega
    have step (i : I) := split_distance (a := d) (b := R+R) hg
      (p := x i) (q := z) ((hxz i).trans (by omega))
    choose v hv hz using step
    have diam (i j : I) : G.dist (v i) (v j) ≤ R+R := by
      have h := hv i
      rw [SimpleGraph.dist_comm] at h
      have b := (hg.dist_triangle.trans (Nat.add_le_add (hxx i j) (hv j)))
      exact (hg.dist_triangle.trans (Nat.add_le_add h b)).trans (by omega)
    have near (i : I) : G.dist (v i) z ≤ R+R := by rw [SimpleGraph.dist_comm]; exact hz i
    obtain ⟨c, hc, hz'⟩ := H.together R v z diam near
    obtain ⟨y, hy, hcy⟩ := ih (R+d-1) (by omega) x c hxx
      (fun i => (hg.dist_triangle.trans (Nat.add_le_add (hv i) (hc i))).trans (by omega))
    exact ⟨y, hy, (hg.dist_triangle.trans (Nat.add_le_add hz' hcy)).trans (by omega)⟩

end HellyGap
