import RankFour.ProjectiveLower
import RankFour.CycleGlue
import RankFour.CycleWitness
import RankFour.MagicOrthogonal
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Orthogonal assembly from isometric slopes. The linear witness already
satisfies the needed orthogonality in the product Hilbert space. -/

namespace RankFour.CycleGraph.Data

open Module
open scoped InnerProductSpace

variable {I T : Type} (g : Data I T) {K E V : Type} [RCLike K]
  [NormedAddCommGroup E] [InnerProductSpace K E] [FiniteDimensional K E]
  [NormedAddCommGroup V] [InnerProductSpace K V] [FiniteDimensional K V]

omit [FiniteDimensional K E] in
private theorem projective_assemble (v : I → (End K E)ˣ)
    (hv : ∀ j, v j ∈ Signed.isometries K E)
    (X : Slot → E →ₗ[K] V) (R : T → E →ₗ[K] V)
    (axis : ∀ i j x y, ⟪X i x, X j y⟫_K = if i = j then ⟪x,y⟫_K else 0)
    (inj : ∀ t, Function.Injective (R t))
    (hit : ∀ t i x y, ⟪R t x, X i y - X (i+1) ((g.factor v t i).val y)⟫_K = 0) :
    g.Projective K (finrank K E) (finrank K V) := by
  have orth (j : I) (a b : Magic.Outcome) (x y : E) :
      ⟪X (g.loc j a) x,X (g.loc j b) y⟫_K = if a = b then ⟪x,y⟫_K else 0 := by
    simp only [axis, (g.loc_injective j).eq_iff]
  choose P hP off base p₀ p₁ using
    fun j => Magic.orthogonal_upper _ (orth j) (v j) (hv j)
  have port (t : T) (i : Slot) (x y : E) :
      ⟪R t x,P (g.wire t i) (Magic.output (g.neg t i)) y⟫_K = 0 := by
    cases h : g.neg t i
    · rw [p₀]
      simpa [loc, offset, g.correct, factor, h] using hit t i x y
    · rw [p₁]
      simpa [loc, offset, g.correct, factor, h] using hit t i x y
  let M := g.glue X P R
  have full (i : g.Vertex) : Function.Injective (M i) := by
    rcases i with i | ⟨j,a⟩ | t
    · apply (injective_iff_map_eq_zero (X i)).mpr
      intro x hx
      have e := axis i i x x
      rw [hx, inner_zero_left, ite_eq_left rfl] at e
      exact inner_self_eq_zero.mp e.symm
    · exact hP _ _
    · exact inj _
  refine ⟨V,inferInstance,inferInstance,inferInstance,fun i => LinearMap.range (M i),rfl,
    fun i => LinearMap.finrank_range_of_inj (full i),?_⟩
  rintro i j h _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  unfold M
  rcases h with ⟨j,a,b,rfl,rfl,h⟩ | ⟨t,i,rfl,rfl⟩ | ⟨t,i,rfl,rfl⟩ | ⟨i,j,rfl,rfl,h⟩
  · rw [g.glue_cell base, g.glue_cell base]
    exact off j a b h x y
  · rw [Data.port, g.glue_cell base]
    exact port t i x y
  · rw [Data.port, g.glue_cell base]
    exact inner_eq_zero_symm.mp (port t i y x)
  · exact (axis i j x y).trans (ite_eq_right h)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace K F]

private abbrev Hilbert (F E : Type) := WithLp 2 (PiLp 2 (fun _ : Slot => E) × F)

private noncomputable def lift : Ambient F E ≃ₗ[K] Hilbert F E :=
  (((WithLp.linearEquiv 2 K (Slot → E)).symm).prodCongr (LinearEquiv.refl K F)).trans
    (WithLp.linearEquiv 2 K _).symm

omit [FiniteDimensional K E] in
private theorem lift_axis (z : Ambient F E) (i : Slot) (x : E) :
    ⟪lift (K := K) z, lift (K := K) (Xaxis (K := K) i x)⟫_K =
      ⟪Yaxis (K := K) i z,x⟫_K := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  change (∑ j, ⟪z.1 j, (Xaxis (K := K) (F := F) i x).1 j⟫_K) + ⟪z.2, (0:F)⟫_K =
    ⟪z.1 i,x⟫_K
  rw [inner_zero_right, add_zero, Finset.sum_eq_single i]
  · simp [Xaxis]
  · intro j _ ne
    simp [Xaxis, Pi.single_eq_of_ne ne]
  · simp

theorem projective_upper (v : I → (End K E)ˣ) (s : ℕ)
    (hv : ∀ j, v j ∈ Signed.isometries K E)
    (tests : ∀ t, (g.product v t) ^ 2 = 1 ∧
      finrank K (LinearMap.range ((g.product v t).val - 1)) ≤ s) :
    g.Projective K (finrank K E) (4 * finrank K E + s) := by
  let W := EuclideanSpace K (Fin s)
  have fit (t : T) : FourCycle.Fits (g.factor v t 0) (g.factor v t 1)
      (g.factor v t 2) (g.factor v t 3) W := by
    refine FourCycle.fits_of_involution _ _ _ _ (by norm_num) ?_ ?_
    · exact congrArg Units.val ((pow_two _).symm.trans (tests t).1)
    · rw [show finrank K W = s from finrank_euclideanSpace_fin]
      exact (tests t).2
  choose X Y diag _ back using fun t => g.witness W v t (fit t)
  let U : Ambient W E ≃ₗ[K] Hilbert W E := lift
  have dim : finrank K (Hilbert W E) = 4 * finrank K E + s := by
    rw [← U.finrank_eq, finrank_prod, finrank_pi_fintype]
    simp [Slot, W]
  rw [← dim]
  refine g.projective_assemble v hv
    (fun i => U.toLinearMap.comp (Xaxis i))
    (fun t => U.toLinearMap.comp (X t)) ?_ ?_ ?_
  · intro i j x y
    change ⟪lift (K := K) (Xaxis (K := K) (F := W) i x),
      lift (K := K) (Xaxis (K := K) (F := W) j y)⟫_K = _
    rw [lift_axis, ← LinearMap.comp_apply, axes]
    by_cases hi : j = i
    · subst j; simp
    · simp [hi, Ne.symm hi]
  · intro t x y e
    have a : X t x = X t y := U.injective e
    simpa only [← LinearMap.comp_apply, diag, LinearMap.id_apply] using congrArg (Y t) a
  · intro t i x y
    let A := g.factor v t i
    have iso : A ∈ Signed.isometries K E := by
      unfold A factor
      split
      · rw [← neg_one_mul]
        exact (Signed.isometries K E).mul_mem (Signed.neg_one_mem K E) (hv _)
      · exact hv _
    let z := X t x
    have eq : Yaxis (K := K) i z = A⁻¹.val (Yaxis (K := K) (i+1) z) :=
      sub_eq_zero.mp (back t i x)
    change ⟪lift (K := K) z,
        lift (K := K) (Xaxis (K := K) i y) -
        lift (K := K) (Xaxis (K := K) (i+1) (A.val y))⟫_K = 0
    rw [inner_sub_right, lift_axis, lift_axis, eq, ← iso, ← mul_apply_eq_comp, Units.mul_inv,
      one_apply_eq_self, sub_self]

end RankFour.CycleGraph.Data
