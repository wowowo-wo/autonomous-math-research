import RankFour.FourCycle
import RankFour.CycleGraph

/-! Extraction from an arbitrary saturated representation of a cycle graph. The same four choices of axis coordinates are used in all tests. -/

namespace RankFour.CycleGraph.Data

open Module

variable {I T K V E : Type} (g : Data I T) [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E] [FiniteDimensional K V] [FiniteDimensional K E]
  {S : g.Vertex → Submodule K V}

private def asUnit (L : E ≃ₗ[K] E) : (End K E)ˣ :=
  ⟨L.toLinearMap, L.symm.toLinearMap,
    LinearMap.ext L.apply_symm_apply, LinearMap.ext L.symm_apply_apply⟩

omit [FiniteDimensional K E] in
private theorem slope (two : (2 : K) ≠ 0) (dim : finrank K V = 4 * finrank K E)
    (fit : Fits (Single g.adj) (finrank K E) S)
    (e : ∀ i, E ≃ₗ[K] S (g.axis i)) (j : I) :
    ∃ T : (End K E)ˣ, ∀ (b : Bool) (x : E),
      (e (g.slot j) x).val -
        (e (g.slot j + 1) ((if b then -T else T).val x)).val ∈
        S (g.cell j (Magic.output b)) := by
  have h := Magic.extraction two dim (g.cell_fits fit j)
  obtain ⟨L, h⟩ := h
  let src : S (g.axis (g.slot j)) ≃ₗ[K] (S ∘ g.cell j) (Magic.base false) :=
    LinearEquiv.ofEq _ _ (by simp)
  let dst : (S ∘ g.cell j) (Magic.base true) ≃ₗ[K] S (g.axis (g.slot j + 1)) :=
    LinearEquiv.ofEq _ _ (by simp)
  let U := asUnit (((((e (g.slot j)).trans src).trans L).trans dst).trans (e (g.slot j + 1)).symm)
  have u (x : E) : e (g.slot j + 1) (U.val x) = dst (L (src (e (g.slot j) x))) :=
    (e _).apply_symm_apply _
  refine ⟨-U, ?_⟩
  intro b x
  cases b
  · apply (h _).1.mpr
    refine ⟨src (e (g.slot j) x), ?_⟩
    simp [u, sub_eq_add_neg, dst, src]
    rfl
  · apply (h _).2.mpr
    refine ⟨src (e (g.slot j) x), ?_⟩
    simp [u,dst,src]
    rfl

private theorem axis_span
    (dim : finrank K V = 4 * finrank K E) (e : ∀ i, E ≃ₗ[K] S (g.axis i))
    (P : g.Vertex → End K V) (ranges : ∀ i, LinearMap.range (P i) = S i)
    (idem : ∀ i, P i * P i = P i)
    (kill : ∀ i j, j ∈ g.adj i → P i * P j = 0) (y : V) :
    ∃ x : Slot → E, ∑ i, (e i (x i)).val = y := by
  let X (i : Slot) := (S (g.axis i)).subtype.comp (e i).toLinearMap
  let L := LinearMap.lsum K (fun _ : Slot => E) K X
  have hit (i : Slot) (x : E) : X i x ∈ LinearMap.range (P (g.axis i)) := by
    rw [ranges]
    exact (e i x).property
  have read (x : Slot → E) (i : Slot) : P (g.axis i) (L x) = X i (x i) := by
    change P (g.axis i) (∑ j, X j (x j)) = _
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨a,ha⟩ := hit i (x i)
      rw [← ha]
      exact LinearMap.congr_fun (idem _) a
    · intro j _ n
      obtain ⟨a,ha⟩ := hit j (x j)
      rw [← ha]
      exact LinearMap.congr_fun (kill _ _ (g.axis_adj (Ne.symm n))) a
    · simp
  have inj : Function.Injective L := by
    intro x z h
    funext i
    apply (e i).injective
    apply Subtype.ext
    change X i (x i) = X i (z i)
    rw [← read, h, read]
  have full : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj inj, finrank_pi_fintype, dim]
    simp [Slot]
  exact LinearMap.range_eq_top.mp full y

/-- Extract in specified coordinates, retaining both graph inclusions. -/
theorem extractWith (two : (2 : K) ≠ 0) (dim : finrank K V = 4 * finrank K E)
    (fit : Fits (Single g.adj) (finrank K E) S)
    (e : ∀ i, E ≃ₗ[K] S (g.axis i)) :
    ∃ v : I → (End K E)ˣ,
      (∀ (j : I) (b : Bool) (x : E),
        (e (g.slot j) x).val -
          (e (g.slot j + 1) ((if b then -v j else v j).val x)).val ∈
          S (g.cell j (Magic.output b))) ∧
      ∀ t, g.product v t = 1 := by
  choose v hv using slope g two dim fit e
  obtain ⟨P,ranges,idem,kill⟩ := Magic.projections fit
  refine ⟨v, hv, fun t => ?_⟩
  let p := P (g.test t)
  let f := LinearEquiv.ofFinrankEq (R := K) (LinearMap.range p) E
    (by rw [show LinearMap.range p = S (g.test t) from ranges _, fit.1])
  let q := f.toLinearMap.comp p.rangeRestrict
  let X (i : Slot) := (S (g.axis i)).subtype.comp (e i).toLinearMap
  let L (i : Slot) : End K E := q.comp (X i)
  have onto (y : E) : ∃ x : Slot → E, ∑ i, L i (x i) = y := by
    obtain ⟨z,hz⟩ := f.surjective y
    obtain ⟨u,hu⟩ := z.property
    obtain ⟨x,hx⟩ := axis_span g dim e P ranges idem kill u
    refine ⟨x, ?_⟩
    change ∑ i, q (e i (x i)).val = y
    rw [← map_sum, hx, ← hz]
    exact congrArg f (Subtype.ext hu)
  have cross (i : Slot) (x : E) :
      L i x = L (i+1) ((g.factor v t i).val x) := by
    have h := hv (g.wire t i) (g.neg t i) x
    rw [g.correct] at h
    change X i x - X (i+1) ((g.factor v t i).val x) ∈ S (g.port t i) at h
    rw [← ranges] at h
    obtain ⟨a,ha⟩ := h
    apply sub_eq_zero.mp
    change q (X i x) - q (X (i+1) ((g.factor v t i).val x)) = 0
    rw [← map_sub, ← ha]
    change f (p.rangeRestrict (P (g.port t i) a)) = 0
    have hz : p.rangeRestrict (P (g.port t i) a) = 0 :=
      Subtype.ext (LinearMap.congr_fun (kill _ _ (g.test_adj t i)) a)
    rw [hz, map_zero]
  exact FourCycle.product_of_rows _ _ _ _ L onto (cross 0) (cross 1) (cross 2) (cross 3)

/-- At the clique bound, a fit realizes every one of the cycle products. -/
theorem extract (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (two : (2 : K) ≠ 0) (dim : finrank K V = 4 * finrank K E)
    (fit : Fits (Single g.adj) (finrank K E) S) :
    ∃ v : I → (End K E)ˣ, ∀ t, g.product v t = 1 := by
  let e (i : Slot) := LinearEquiv.ofFinrankEq (R := K) E (S (g.axis i)) (fit.1 _).symm
  obtain ⟨v,_,h⟩ := g.extractWith two dim fit e
  exact ⟨v,h⟩

end RankFour.CycleGraph.Data
