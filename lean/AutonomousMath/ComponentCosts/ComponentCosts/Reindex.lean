import ComponentCosts.Vertex

/-! In one layer the test on vertex differences is equivalent to
the timed relation budget on enumerated coordinates. -/

namespace ComponentCosts.Gadget

open Observations Slots

variable {X I : Type} [MetricSpace X] [DecidableEq X] {m : ℕ}
  (R : I → Set X) (loc : Fin m ≃ X × Fin 1) (K : Type) [Field K] (d : ℕ)

omit [MetricSpace X] [DecidableEq X] in
private def reindex : (X → Fin d → K) ≃ₗ[K] (Fin m → Fin d → K) :=
  LinearEquiv.funCongrLeft K (Fin d → K) (loc.trans (Equiv.prodUnique X (Fin 1)))

omit [MetricSpace X] in
private theorem reindex_delta (i j : Fin m) (w : Fin d → K) :
    reindex loc K d (delta (loc i).1 (loc j).1 w) =
      difference K (Fin d → K) i j w := by
  let e := loc.trans (Equiv.prodUnique X (Fin 1))
  funext l
  change (Pi.single (e i) w : X → Fin d → K) (e l) - (Pi.single (e j) w : X → Fin d → K) (e l) =
    (Pi.single i w : Fin m → Fin d → K) l - (Pi.single j w : Fin m → Fin d → K) l
  simp only [Pi.single_apply, e.apply_eq_iff_eq]

private theorem kernel_le_iff (i : I) (t : ℝ) (P : Submodule K (Fin m → Fin d → K)) :
    kernelAt R loc K d i t ≤ P ↔
      ∀ x ∈ R i, ∀ y ∈ R i, dist x y ≤ t →
        ∀ w : Fin d → K, reindex loc K d (delta x y w) ∈ P := by
  unfold kernelAt edgeSpan
  constructor
  · intro h x hx y hy hxy w
    let e := loc.trans (Equiv.prodUnique X (Fin 1))
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    have he : inside R loc i (a,b) ∧ radius loc (a,b) ≤ t :=
      ⟨⟨hx, hy, Subsingleton.elim _ _⟩, hxy⟩
    have l := (iSup_le_iff.mp (iSup_le_iff.mp h (a,b))) he
    change reindex loc K d (delta (loc a).1 (loc b).1 w) ∈ P
    rw [reindex_delta]
    exact l ⟨w, rfl⟩
  · intro h
    refine iSup_le fun e => iSup_le fun he => ?_
    rintro _ ⟨w, rfl⟩
    rw [← reindex_delta loc K d]
    exact h _ he.1.1 _ he.1.2.1 he.2 w

/-- The birth and deadline tests exactly recover the two inclusions at
every nonnegative time, without imposing any closure on the ranges. -/
theorem test_iff_timed (r : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    Test R dist q K d r ↔ Timed R loc K d q r := by
  let e := reindex loc K d
  constructor
  · rintro ⟨L, hL, j, s, v, cost, nonneg, valid, cover⟩
    refine ⟨L, hL, j, s, fun l => e (v l), cost, nonneg, ?_⟩
    intro i t _
    constructor
    · apply generated_le
      intro l hl
      apply kernel_mono R loc K d hl.1 hl.2
      exact valid l ((kernelAt R loc K d (j l) (s l)).comap e.toLinearMap)
        ((kernel_le_iff R loc K d (j l) (s l) _).mp le_rfl)
    · apply (kernel_le_iff R loc K d i t _).mpr
      intro x hx y hy hxy w
      let P := generated R K j s (fun l => e (v l)) i (q*t)
      apply cover i x hx y hy w (P.comap e.toLinearMap)
      intro l hj hs
      exact generator_mem R K j s (fun k => e (v k)) l i (q*t)
        ⟨hj, hs.trans (mul_le_mul_of_nonneg_left hxy (zero_le_one.trans hq))⟩
  · rintro ⟨L, hL, j, s, v, cost, nonneg, timed⟩
    refine ⟨L, hL, j, s, fun l => e.symm (v l), cost, nonneg, ?_, ?_⟩
    · intro l P hP
      have h := (timed (j l) (s l) (nonneg l)).1
        (generator_mem R K j s v l (j l) (s l) ⟨Set.Subset.rfl, le_rfl⟩)
      have le : kernelAt R loc K d (j l) (s l) ≤ P.comap e.symm.toLinearMap := by
        apply (kernel_le_iff R loc K d _ _ _).mpr
        intro x hx y hy hxy w
        change e.symm (e (delta x y w)) ∈ P
        rw [e.symm_apply_apply]
        exact hP x hx y hy hxy w
      exact le h
    · intro i x hx y hy w P hP
      have h := (kernel_le_iff R loc K d i (dist x y) _).mp
        (timed i (dist x y) dist_nonneg).2 x hx y hy le_rfl w
      have le : generated R K j s v i (q * dist x y) ≤ P.comap e.symm.toLinearMap := by
        apply generated_le
        exact fun l hl => hP l hl.1 hl.2
      have mem : e.symm (e (delta x y w)) ∈ P := le h
      rwa [e.symm_apply_apply] at mem

end ComponentCosts.Gadget
