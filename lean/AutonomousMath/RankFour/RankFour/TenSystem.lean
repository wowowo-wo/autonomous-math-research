import RankFour.TenData
import RankFour.SignedShift
import RankFour.Exact

namespace RankFour.Ten

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private def adjust (v : Index → (Module.End K E)ˣ) (i : Slot) : (Module.End K E)ˣ :=
  ![1, v 0, v 1 * v 0, v 2 * v 1 * v 0] i

private def norm (v : Index → (Module.End K E)ˣ) (j : Index) : (Module.End K E)ˣ :=
  (adjust v (slot j + 1))⁻¹ * v j * adjust v (slot j)

private theorem norm_product (v : Index → (Module.End K E)ˣ) (t : Test) :
    product (norm v) t = product v t := by
  have hf (i : Slot) :
      factor (norm v) t i = (adjust v (i+1))⁻¹ * factor v t i * adjust v i := by
    simp only [factor, norm, correct]
    split <;> simp
  unfold product
  rw [hf, hf, hf, hf]
  change (1 : (Module.End K E)ˣ)⁻¹ * _ * adjust v 3 * ((adjust v 3)⁻¹ * _ * adjust v 2) *
    ((adjust v 2)⁻¹ * _ * adjust v 1) * ((adjust v 1)⁻¹ * _ * 1) = _
  simp [mul_assoc]

private theorem impossible [Nontrivial E] [FiniteDimensional K E] [NeZero (2 : K)]
    (v : Index → (Module.End K E)ˣ) (h : ∀ t, product v t = 1)
    (z : v 0 = 1) (o : v 1 = 1) (w : v 2 = 1) (r : v 3 = 1) : False := by
  have a : v 6 * v 4 = 1 := by
    have e : v 3 * v 6 * v 1 * v 4 = 1 := h 5
    simpa [r, o] using e
  have a' : v 6 * v 5 = 1 := by
    have e : v 3 * v 6 * v 5 * v 0 = 1 := h 6
    simpa [r, z] using e
  have b : v 8 * v 7 = 1 := by
    have e : v 8 * v 2 * v 7 * v 0 = 1 := h 7
    simpa [w, z] using e
  have c : v 10 * v 9 = 1 := by
    have e : v 10 * v 2 * v 9 * v 0 = 1 := h 8
    simpa [w, z] using e
  have d : v 12 * v 11 = 1 := by
    have e : v 3 * v 12 * v 1 * v 11 = 1 := h 9
    simpa [r, o] using e
  have sq : v 11 = v 4 * v 4 := by
    have e : v 3 * v 12 * v 5 * v 4 = 1 := h 1
    apply mul_left_cancel (a := v 12)
    rw [d]
    simpa [r, mul_left_cancel (a'.trans a.symm), mul_assoc] using e.symm
  have conj : v 9 * v 4 = v 11 * v 9 := by
    have e : v 10 * v 12 * v 9 * v 4 = 1 := h 2
    apply mul_left_cancel (a := v 10 * v 12)
    simpa [← mul_assoc, mul_assoc (v 10) (v 12) (v 11), d, c] using e
  have comm : v 7 * v 11 = v 11 * v 7 := by
    have e : v 8 * v 12 * v 7 * v 11 = 1 := h 3
    apply mul_left_cancel (a := v 8 * v 12)
    simpa [← mul_assoc, mul_assoc (v 8) (v 12) (v 11), d, b] using e
  rw [sq] at conj comm
  have rev : (v 9)⁻¹ * (v 4 * v 4) = v 4 * (v 9)⁻¹ := by
    rw [← mul_inv_eq_iff_eq_mul.mpr conj, ← mul_assoc, inv_mul_cancel_left]
  have ba : v 7 * v 4 = v 4 * v 7 :=
    Units.ext (commuteOfSquareConjugate _ _ _ _ (v 9).mul_inv
      (congrArg Units.val rev) (congrArg Units.val comm))
  have e : -v 8 * v 6 * v 7 * v 4 = 1 := h 4
  rw [neg_mul, neg_mul, neg_mul, mul_assoc, ba, ← mul_assoc, mul_assoc _ (v 6), a,
    mul_one, b] at e
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have ex : -x = x := congrArg (fun u : (Module.End K E)ˣ => u.val x) e
  have ex' : (2 : K) • x = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact ex
  exact hx ((smul_eq_zero.mp ex').resolve_left (NeZero.ne _))

theorem lower [Nontrivial E] [FiniteDimensional K E] [NeZero (2 : K)]
    (v : Index → (Module.End K E)ˣ) (h : ∀ t, product v t = 1) : False := by
  refine impossible (norm v) (fun t => (norm_product v t).trans (h t)) ?_ ?_ ?_ ?_
  · change (v 0)⁻¹ * v 0 * 1 = 1
    simp
  · change (v 1 * v 0)⁻¹ * v 1 * v 0 = 1
    rw [mul_assoc, inv_mul_cancel]
  · change (v 2 * v 1 * v 0)⁻¹ * v 2 * (v 1 * v 0) = 1
    rw [mul_assoc, ← mul_assoc (v 2), inv_mul_cancel]
  · change (1 : (Module.End K E)ˣ)⁻¹ * v 3 * (v 2 * v 1 * v 0) = 1
    rw [inv_one, one_mul, ← mul_assoc, ← mul_assoc]
    exact h 0

private def good (U : (Module.End K E)ˣ) : Prop :=
  U ^ 2 = 1 ∧ Module.finrank K (LinearMap.range (U.val - 1)) ≤ 1

private theorem good_one : good (1 : (Module.End K E)ˣ) := by
  refine ⟨one_pow _, ?_⟩
  rw [Units.val_one, sub_self, LinearMap.range_zero, Submodule.finrank_eq_zero.mpr rfl]
  exact Nat.zero_le _

private theorem good_rel [FiniteDimensional K E] (X Y : (Module.End K E)ˣ)
    (h : (X / Y) ^ 2 = 1)
    (r : Module.finrank K (LinearMap.range (X.val - Y.val)) ≤ 1) :
    good (Y⁻¹ * X) := by
  constructor
  · rw [div_eq_mul_inv, pow_two] at h
    rw [← mul_assoc, mul_inv_eq_one] at h
    rw [pow_two, mul_assoc, ← mul_assoc X, h, inv_mul_cancel]
  · have eq : (Y⁻¹ * X).val - 1 = (Y⁻¹).val * (X.val - Y.val) := by
      rw [mul_sub, Units.inv_mul, Units.val_mul]
    rw [eq]
    change Module.finrank K (LinearMap.range ((Y⁻¹).val.comp (X.val - Y.val))) ≤ 1
    rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans r

private theorem good_negative [FiniteDimensional K E] (X Y : (Module.End K E)ˣ)
    (h : (X / Y) ^ 2 = 1)
    (r : Module.finrank K (LinearMap.range (X.val + Y.val)) ≤ 1) :
    good (-(X⁻¹ * Y)) := by
  have e : -(X⁻¹ * Y) = (-X)⁻¹ * Y := by simp
  rw [e]
  apply good_rel
  · rw [div_neg_eq_neg_div, neg_sq, ← inv_div, inv_pow, h, inv_one]
  · rw [Units.val_neg, sub_neg_eq_add, add_comm]
    exact r

private theorem negative_product (X Y : (Module.End K E)ˣ) :
    -Y⁻¹ * X⁻¹ * Y * X = -((X * Y)⁻¹ * (Y * X)) := by
  rw [neg_mul, neg_mul, neg_mul, mul_assoc, ← mul_inv_rev]

/-- A single assignment works for all ten tests. -/
theorem upper_in (K : Type) [Field K] (d : ℕ) [NeZero d]
    (H : Subgroup (Module.End K (Fin d → K))ˣ)
    (cy : Signed.cycle ∈ H) (sg : Signed.signs ∈ H) (ro : Signed.reorder ∈ H) :
    ∃ v : Index → (Module.End K (Fin d → K))ˣ, (∀ i, v i ∈ H) ∧ ∀ t, (product v t) ^ 2 = 1 ∧
      Module.finrank K (LinearMap.range ((product v t).val - 1)) ≤ 1 := by
  obtain ⟨A, B, C, ma, mb, mc, ha, hb, hc, he, hf⟩ := Signed.shiftWitness_in K d H cy sg ro
  let D := A * A
  let v : Index → (Module.End K (Fin d → K))ˣ :=
    ![1, 1, 1, 1, A, A, A⁻¹, B, B⁻¹, C, C⁻¹, D, D⁻¹]
  refine ⟨v, ?_, ?_⟩
  · intro i
    have md : D ∈ H := H.mul_mem ma ma
    fin_cases i
    · exact H.one_mem
    · exact H.one_mem
    · exact H.one_mem
    · exact H.one_mem
    · exact ma
    · exact ma
    · exact H.inv_mem ma
    · exact mb
    · exact H.inv_mem mb
    · exact mc
    · exact H.inv_mem mc
    · exact md
    · exact H.inv_mem md
  intro t
  change good (product v t)
  fin_cases t
  · change good ((1 : (Module.End K (Fin d → K))ˣ) * 1 * 1 * 1)
    simp [good_one]
  · change good (1 * D⁻¹ * A * A)
    rw [one_mul, mul_assoc, inv_mul_cancel]
    exact good_one
  · change good (C⁻¹ * D⁻¹ * C * A)
    rw [mul_assoc, ← mul_inv_rev]
    exact good_rel _ _ he ha
  · change good (B⁻¹ * D⁻¹ * B * D)
    rw [mul_assoc, ← mul_inv_rev, show B * D = D * B from hb, inv_mul_cancel]
    exact good_one
  · change good (-B⁻¹ * A⁻¹ * B * A)
    rw [negative_product A B]
    exact good_negative _ _ hf hc
  · change good (1 * A⁻¹ * 1 * A)
    simp [good_one]
  · change good (1 * A⁻¹ * A * 1)
    simp [good_one]
  · change good (B⁻¹ * 1 * B * 1)
    simp [good_one]
  · change good (C⁻¹ * 1 * C * 1)
    simp [good_one]
  · change good (1 * D⁻¹ * 1 * D)
    simp [good_one]

theorem upper (K : Type) [Field K] (d : ℕ) [NeZero d] :
    ∃ v : Index → (Module.End K (Fin d → K))ˣ, ∀ t, (product v t) ^ 2 = 1 ∧
      Module.finrank K (LinearMap.range ((product v t).val - 1)) ≤ 1 := by
  simpa using upper_in K d ⊤ (by simp) (by simp) (by simp)

end RankFour.Ten
