import PlaneFit.Cycle
import PlaneFit.Geometry
import PlaneFit.Heights

/-!
# A certificate at a prescribed additive tolerance

The observable data are a longest measured pair, a projection, signs,
rounded roots, and a solution of a system of difference constraints.
Completeness allows every consistent sign choice and every symmetric
choice of rounded roots. No coordinate of a true fit is an input.
-/

namespace PlaneFit

variable {V : Type*} {D : V → V → ℝ} {a b : V} {x y X Y : V → ℝ} {ε : ℝ}

/-- The normalized test, including its small-diameter branch. -/
def Test (D : V → V → ℝ) (a b : V) (X Y : V → ℝ) : Prop :=
  (D a b ≤ 10 ∧ X = (fun _ => 0) ∧ Y = (fun _ => 0)) ∨
    (10 < D a b ∧ X = proj D a b ∧
      (∀ i j, -100 * scale D i j ≤ residual D X i j) ∧
      ∃ s t u, Signs (residual D X) (scale D) s ∧
        Rounded (residual D X) t ∧ Rounded (scale D) u ∧ Bands (scale D) t u s Y)

theorem Test.sound (htest : Test D a b X Y) (hD : Table D)
    (hmax : ∀ i j, D i j ≤ D a b) : Fits D (10^28) X Y := by
  rcases htest with ⟨hM, rfl, rfl⟩ | ⟨_, _, hQ, s,t,u,hs,ht,hu,hb⟩
  · intro i j
    simp only [cdist, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_zero, sub_zero, abs_of_nonneg (hD.nn i j)]
    exact (hmax i j).trans (hM.trans (by norm_num))
  · apply hD.fits_of_residual
    intro i j
    rw [sub_sq_comm (Y i)]
    exact hb.squares hs hQ (hD.residual_le X) ht hu hD.scale_ge i j

/-- A unit fit guarantees all the checks preceding the band solver, and
guarantees feasibility after arbitrary consistent choices by the solver. -/
theorem test_choices (hD : Table D) (hmax : ∀ i j, D i j ≤ D a b) (hf : Fits D 1 x y)
    (hM : 10 < D a b) :
    (∀ i j, -100 * scale D i j ≤ residual D (proj D a b) i j) ∧
    (∃ s, Signs (residual D (proj D a b)) (scale D) s) ∧
    ∀ s t u, Signs (residual D (proj D a b)) (scale D) s →
      Rounded (residual D (proj D a b)) t → Rounded (scale D) u →
      (∀ i j, t i j = t j i) → (∀ i j, u i j = u j i) →
      ∃ Y, Bands (scale D) t u s Y := by
  obtain ⟨h, hsq⟩ := projection_bound D a b x y hD.nn hmax hf hM
  have err (i j : V) :
      |residual D (proj D a b) i j - (h j - h i)^2| ≤ 100 * scale D i j := by
    rw [sub_sq_comm (h j)]
    exact hsq i j
  refine ⟨?_, signs_exist (hD.residual_symm _) hD.scale_symm hD.scale_pos err, ?_⟩
  · intro i j
    linarith only [(abs_le.mp (err i j)).1, sq_nonneg (h j - h i)]
  · intro s t u hs ht hu ht' hu'
    apply bands_exist hD.scale_ge hD.scale_symm (scale_triangle hf) _
      (hD.residual_le _) err hs ht hu ht' hu' (fun {_} M {_ _} p => M.closed p)
    intro i j k
    simpa only [scale, hD.diag i, zero_add] using hD.scale_ge j k

/-- Under this condition the algorithm succeeds for any consistent signs
and any symmetric rounding of the two arrays of square roots. -/
def Mandatory (D : V → V → ℝ) (a b : V) : Prop :=
  10 < D a b →
    (∀ i j, -100 * scale D i j ≤ residual D (proj D a b) i j) ∧
    (∃ s, Signs (residual D (proj D a b)) (scale D) s) ∧
    ∀ s t u, Signs (residual D (proj D a b)) (scale D) s →
      Rounded (residual D (proj D a b)) t → Rounded (scale D) u →
      (∀ i j, t i j = t j i) → (∀ i j, u i j = u j i) →
      ∃ Y, Bands (scale D) t u s Y

def Required (D : V → V → ℝ) (a b : V) (ε : ℝ) : Prop :=
  Mandatory (fun i j => D i j / ε) a b

theorem required_of_fit (hD : Table D) (hmax : ∀ i j, D i j ≤ D a b)
    (hε : 0 < ε) (hf : Fits D ε x y) : Required D a b ε :=
  test_choices (hD.div hε)
    (fun i j => div_le_div_of_nonneg_right (hmax i j) hε.le) ((fits_unit_iff hε).mp hf)

theorem Mandatory.passes (hm : Mandatory D a b) (hD : Table D) :
    ∃ X Y, Test D a b X Y := by
  rcases le_or_gt (D a b) 10 with hM | hM
  · exact ⟨_, _, Or.inl ⟨hM, rfl, rfl⟩⟩
  obtain ⟨hl, ⟨s, hs⟩, hb⟩ := hm hM
  let t := fun i j => Real.sqrt (residual D (proj D a b) i j)
  let u := fun i j => Real.sqrt (scale D i j)
  have ht : Rounded (residual D (proj D a b)) t :=
    fun _ _ => ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have hu : Rounded (scale D) u :=
    fun _ _ => ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨Y, hy⟩ := hb s t u hs ht hu
    (fun i j => congrArg Real.sqrt (hD.residual_symm _ i j))
    (fun i j => congrArg Real.sqrt (hD.scale_symm i j))
  exact ⟨_, Y, Or.inr ⟨hM, rfl, hl, s,t,u,hs,ht,hu,hy⟩⟩

/-- An observable certificate for an arbitrary positive tolerance. -/
def Trial (D : V → V → ℝ) (a b : V) (ε : ℝ) (X Y : V → ℝ) : Prop :=
  0 < ε ∧ Test (fun i j => D i j / ε) a b (fun i => X i / ε) (fun i => Y i / ε)

theorem Trial.sound (ht : Trial D a b ε X Y) (hD : Table D)
    (hmax : ∀ i j, D i j ≤ D a b) : Fits D (10^28 * ε) X Y :=
  (fits_div_iff ht.1).mp
    (ht.2.sound (hD.div ht.1) (fun i j => div_le_div_of_nonneg_right (hmax i j) ht.1.le))

theorem Required.passes (hm : Required D a b ε) (hD : Table D) (hε : 0 < ε) :
    ∃ X Y, Trial D a b ε X Y := by
  obtain ⟨X,Y,h⟩ := Mandatory.passes hm (hD.div hε)
  refine ⟨fun i => ε * X i, fun i => ε * Y i, hε, ?_⟩
  simpa only [mul_div_cancel_left₀ _ hε.ne'] using h

theorem trial_complete (hD : Table D) (hmax : ∀ i j, D i j ≤ D a b)
    (hε : 0 < ε) (hf : Fits D ε x y) : ∃ X Y, Trial D a b ε X Y :=
  (required_of_fit hD hmax hε hf).passes hD hε

end PlaneFit
