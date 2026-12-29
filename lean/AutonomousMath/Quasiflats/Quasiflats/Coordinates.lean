import Quasiflats.CoordinatesLinear

/-! # Uniform coordinates for a lattice length

The initial coordinate bound on a finite ball gives a relative estimate
on shorter vectors by taking integer multiples. Longer vectors are divided
into equal steps up to a remainder controlled in the standard basis.
-/

namespace Quasiflats
noncomputable section
open Finset
variable {n : ℕ} {t : L n → ℝ}

namespace Frame
variable {B : ℝ} {W : Mat n}

private theorem basis_bound (s : Size t) (i : Fin n) :
    t (Pi.single i 1) ≤ total t :=
  single_le_sum (f := fun j : Fin n => t (Pi.single j 1))
    (fun _ _ => s.nn _) (mem_univ i)

private theorem short (g : Good t B W) (s : Size t) {v : L n} (hv : t v ≤ B / 5)
    (i : Fin n) : B * |axis W i v| ≤ (5 / 4) * t v := by
  by_cases e : axis W i v = 0
  · rw [e, abs_zero, mul_zero]
    exact mul_nonneg (by norm_num) (s.nn _)
  let a := |axis W i v|
  have ha : 0 < a := abs_pos.mpr e
  let k := ⌊1 / a⌋₊ + 1
  have hk : 1 < (k : ℝ) * a := by
    rw [← div_lt_iff₀ ha]
    simpa [k] using Nat.lt_floor_add_one (1 / a)
  have small : a ≤ 1 / 5 := by
    have f : t ((5 : ℕ) • v) ≤ B := by
      rw [s.hom]
      norm_num
      linarith
    have u := g.unit _ f i
    rw [map_nsmul, nsmul_eq_mul, abs_mul] at u
    norm_num at u
    unfold a
    linarith
  have hk' : (k : ℝ) * a ≤ 5 / 4 := by
    have l := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity : 0 ≤ 1 / a))
    rw [show (k : ℝ) = ⌊1 / a⌋₊ + (1 : ℝ) by simp [k], add_mul, one_mul]
    exact (add_le_add l small).trans (by norm_num)
  by_contra! too
  have hsmall : t (k • v) ≤ B := by
    rw [s.hom]
    apply (mul_le_mul_iff_left₀ ha).mp
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hk' (s.nn v)).trans too.le
  have h := g.unit _ hsmall i
  rw [map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at h
  exact hk.not_ge h

private theorem remainder (g : Good t B W) (s : Size t) (hb : 0 < B)
    (hB : 1000 * total t ≤ B) (i : Fin n) {z : L n} {k : ℕ}
    (hz : ∀ j, |z j| ≤ (k : ℤ)) : B * |axis W i z| ≤ k * ((5 / 4) * total t) := by
  have hS : total t ≤ B / 5 := by linarith
  have repr : axis W i z = ∑ j, (z j : ℝ) * axis W i (Pi.single j 1) := by
    have h (j : Fin n) : (Pi.single j (z j) : L n) = z j • (Pi.single j 1 : L n) := by
      rw [← Pi.single_smul]
      simp
    conv_lhs => rw [← Finset.univ_sum_single z]
    simp only [map_sum, h, map_zsmul]
    simp only [zsmul_eq_mul]
  rw [repr]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hb.le).trans ?_
  unfold total
  rw [mul_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro j _
  have lu := short g s ((basis_bound s j).trans hS) i
  have b : |(z j : ℝ)| ≤ (k : ℝ) := by exact_mod_cast hz j
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul b lu (mul_nonneg hb.le (abs_nonneg _)) (Nat.cast_nonneg k)

theorem Good.upper (g : Good t B W) (s : Size t) (hb : 0 < B)
    (hB : 1000 * total t ≤ B) (v : L n) (i : Fin n) :
    B * |axis W i v| ≤ (3 / 2) * t v := by
  by_cases h : t v ≤ B / 5
  · exact (short g s h i).trans (mul_le_mul_of_nonneg_right (by norm_num) (s.nn v))
  have hv := lt_of_not_ge h
  let k := ⌊10 * t v / B⌋₊ + 1
  have lo : 10 * t v < (k : ℝ) * B := by
    rw [← div_lt_iff₀ hb]
    simpa [k] using Nat.lt_floor_add_one (10 * t v / B)
  have hi : (k : ℝ) * B ≤ 15 * t v := by
    have a := (le_div_iff₀ hb).mp
      (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (s.nn v)) hb.le))
    rw [show (k : ℝ) = ⌊10 * t v / B⌋₊ + (1 : ℝ) by simp [k]]
    linarith
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨w,z,ev,hz⟩ := divide v k hk
  have est : (k : ℝ) * t w ≤ t v + k * total t := by
    have a := s.add v (-z)
    rw [show v + -z = k • w by rw [ev, add_neg_cancel_right], s.neg, s.hom] at a
    exact a.trans (add_le_add_right (s.box z k hz) _)
  have small := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg k)
  have hw : t w ≤ B / 5 := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp
    linarith
  have b := mul_le_mul_of_nonneg_left (short g s hw i) (Nat.cast_nonneg k)
  calc
    B * |axis W i v| = B * |(k : ℝ) * axis W i w + axis W i z| := by
      rw [ev, map_add, map_nsmul, nsmul_eq_mul]
    _ ≤ B * (|(k : ℝ) * axis W i w| + |axis W i z|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hb.le
    _ ≤ (3 / 2) * t v := by
      rw [mul_add, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      linarith [remainder g s hb hB i hz]

end Frame

/-- After a sufficiently fine rescaling, a lattice with a proper homogeneous
length admits uniform coordinates whose image is a net of a prescribed mesh in the sup norm. -/
theorem Size.coordinates (s : Size t) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, B ≤ r * (q : ℝ) →
      ∃ f : L n → (Fin n → ℝ),
        (∀ u v, f (u+v) = f u + f v) ∧
        (∀ z : L n, ∃ v, ∀ i, f v i = B * (z i : ℝ) / (q : ℝ)) ∧
        (∀ u v i, |f u i - f v i| ≤ (3 / 2) * (t (u - v) / (q : ℝ))) ∧
        (∀ u v, t (u - v) / (q : ℝ) ≤ ∑ i, |f u i - f v i|) ∧
        ∀ x : Fin n → ℝ, ∃ v : L n, ∀ i, |f v i - x i| ≤ r := by
  let B := 1000 * (total t + 1)
  have hS : 0 ≤ total t := sum_nonneg fun _ _ => s.nn _
  have hb : 0 < B := by unfold B; linarith
  have hB : 1000 * total t ≤ B := by unfold B; linarith
  obtain ⟨W,g⟩ := Frame.choose s (B := B) fun i => (Frame.basis_bound s i).trans (by linarith)
  refine ⟨B, hb, ?_⟩
  intro q hq
  have hq' : 0 < (q : ℝ) := pos_of_mul_pos_right (hb.trans_le hq) hr.le
  let f (v : L n) (i : Fin n) := B * Frame.axis W i v / (q : ℝ)
  have diff (u v : L n) (i : Fin n) :
      |f u i - f v i| = B * |Frame.axis W i (u - v)| / (q : ℝ) := by
    unfold f
    rw [← sub_div, ← mul_sub, ← map_sub, abs_div, abs_mul, abs_of_pos hq', abs_of_pos hb]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    funext i
    simp only [f, Pi.add_apply, map_add, mul_add, add_div]
  · intro z
    obtain ⟨v,hv⟩ := g.integral z
    exact ⟨v, fun i => by unfold f; rw [hv]⟩
  · intro u v i
    rw [diff, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (g.upper s hb hB _ _) hq'.le
  · intro u v
    simp_rw [diff, div_eq_mul_inv, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (g.lower s _) (inv_nonneg.mpr hq'.le)
  intro x
  let z (i : Fin n) := ⌊x i * q / B⌋
  obtain ⟨v,hv⟩ := g.integral z
  refine ⟨v, fun i => ?_⟩
  have lo : (z i : ℝ) * B ≤ x i * q := (le_div_iff₀ hb).mp (Int.floor_le _)
  have hi : x i * q < ((z i : ℝ) + 1) * B := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  unfold f
  rw [hv, abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add', div_le_iff₀ hq']
  constructor
  · linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ hq']
    linarith

end
end Quasiflats
