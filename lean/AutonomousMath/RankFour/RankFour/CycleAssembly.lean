import RankFour.CycleGlue
import RankFour.MagicUpper
import RankFour.CycleWitness

/-! Exact maps for the squares and a common spare dimension for all tests. -/

namespace RankFour.CycleGraph.Data

open Module

variable {I T : Type} (g : Data I T) [Finite I] [Finite T]

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {d : ℕ}

private theorem inv_neg_unit {E : Type} [AddCommGroup E] [Module K E]
    (u : (End K E)ˣ) : (-u)⁻¹ = -u⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [neg_mul_neg, mul_inv_cancel]

theorem assemble (two : (2 : K) ≠ 0)
    (v : I → (End K (Fin d → K))ˣ)
    (X : Slot → (Fin d → K) →ₗ[K] V) (Y : Slot → V →ₗ[K] (Fin d → K))
    (R : T → (Fin d → K) →ₗ[K] V) (L : T → V →ₗ[K] (Fin d → K))
    (hXY : ∀ i j, (Y i).comp (X j) = if i = j then LinearMap.id else 0)
    (hRL : ∀ t, (L t).comp (R t) = LinearMap.id)
    (out : ∀ t i x, L t (X i x - X (i+1) ((g.factor v t i).val x)) = 0)
    (back : ∀ t i x, Y i (R t x) - ((g.factor v t i)⁻¹).val (Y (i+1) (R t x)) = 0) :
    BlockFit K g.adj d (finrank K V) := by
  have orth (j : I) (a b : Magic.Outcome) :
      (Y (g.loc j a)).comp (X (g.loc j b)) = if a = b then LinearMap.id else 0 := by
    simp only [hXY, (g.loc_injective j).eq_iff]
  choose P Q hPQ off hP hQ p₀ q₀ p₁ q₁ using
    fun j => Magic.upper two (fun a => X (g.loc j a)) (fun a => Y (g.loc j a)) (orth j) (v j)
  refine g.glue_fit X Y P Q R L hXY hPQ hRL hP hQ off ?_ ?_
  · intro t i
    apply LinearMap.ext
    intro x
    have e := out t i x
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    cases h : g.neg t i
    · rw [p₀]
      simpa [loc, offset, g.correct, factor, h] using e
    · rw [p₁]
      simpa [loc, offset, g.correct, factor, h] using e
  · intro t i
    apply LinearMap.ext
    intro x
    have e := back t i x
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    cases h : g.neg t i
    · rw [q₀]
      apply smul_eq_zero.mpr
      exact Or.inr (by simpa [loc, offset, g.correct, factor, h] using e)
    · rw [q₁]
      simp only [factor, h, ite_true, inv_neg_unit, Units.val_neg, LinearMap.neg_apply, sub_neg_eq_add] at e
      apply smul_eq_zero.mpr
      exact Or.inr (by simpa [loc, offset, g.correct, factor, h] using e)

end RankFour.CycleGraph.Data
