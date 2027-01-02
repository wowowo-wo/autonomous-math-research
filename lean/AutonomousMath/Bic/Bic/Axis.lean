import Bic.SectorSelect
import Bic.Transverse

/-! # A contraction on normalized transverse distances -/
open Set
noncomputable section
namespace Bic.Sector
variable {X : Type*} [MetricSpace X] {i : Sector → X} {σ : X → X → ℝ → X}

theorem same_radius (p q : Sector) (he : p.r = q.r) : gauge p q = |p.x-q.x| := by
  unfold gauge
  rw [he,sub_self]
  simp [cost,ell,Real.sqrt_sq_eq_abs]

theorem quarter (h : Hyper X) (hi : Model i) (ht : Tight i)
    (hσ : ExtendsBicombing ∅ σ) (hr : Radial i true σ)
    (z : X) {r : ℝ} (hp : 0 ≤ r) (hz : dist z (i o) = 4*r) :
    dist (σ (i o) z (1/4)) (i (axis r hp)) ≤
      7 / 32 * dist z (i (axis (4*r) (by positivity))) := by
  let A := dist z (i (axis (4*r) (by positivity)))
  have hu : 100*A ≤ 4*r := transverse hi h ht (by positivity) hz
  have ha : 0 ≤ A := dist_nonneg
  let p : Sector := ⟨4*r,A/2,by positivity,by linarith⟩
  have he : dist z (i p) ≤ 3*A/4 := by
    apply (improve_axis hi h ht (by positivity) hz p rfl).trans
    exact max_le (show A/2 ≤ 3*A/4 by linarith) (show A-A/2/2 ≤ 3*A/4 by linarith)
  have hq : (1:ℝ)/4 ∈ I := by constructor <;> norm_num
  have hx : dist (i (shrink true p (1/4))) (i (axis r hp)) = A/32 := by
    rw [hi,same_radius]
    · simp only [shrink,dite_eq_left hq,p,axis,ite_true,sub_zero]
      rw [abs_of_nonneg (by positivity)]
      ring
    · simp only [shrink,dite_eq_left hq,p,axis]
      ring
  have hd := hσ.conical (i o) z (i o) (i p) (1/4) hq
  rw [hr p _ hq,mix,dist_self] at hd
  apply (dist_triangle _ (i (shrink true p (1/4))) _).trans
  rw [hx]
  change _ ≤ 7/32*A
  linarith

theorem only_axis (h : Hyper X) (hi : Model i) (ht : Tight i)
    (hσ : ExtendsBicombing ∅ σ) (hr : Radial i true σ)
    {z : ℝ → X} (hz : BasedRay σ (i o) z) (r : ℝ) (hp : 0 ≤ r) :
    z r = i (axis r hp) := by
  have step (n : ℕ) : ∀ t : ℝ, ∀ ht' : 0 ≤ t,
      dist (z t) (i (axis t ht')) ≤ (7/8:ℝ)^n * t := by
    induction n with
    | zero =>
      intro t h0
      have hu := transverse hi h ht h0 (hz.norm t h0)
      rw [pow_zero,one_mul]
      linarith
    | succ n ih =>
      intro t h0
      have h4 : 0 ≤ 4*t := by positivity
      have hd := quarter h hi ht hσ hr _ h0 (hz.norm (4*t) h4)
      rw [hz.2.2 _ h4 (1/4) (by constructor <;> norm_num),
        show (1:ℝ)/4 * (4*t) = t by ring] at hd
      rw [pow_succ]
      linarith only [hd, ih _ h4]
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)).mul_const r
  rw [zero_mul] at he
  exact ge_of_tendsto' he (fun n => step n r hp)
end Bic.Sector
