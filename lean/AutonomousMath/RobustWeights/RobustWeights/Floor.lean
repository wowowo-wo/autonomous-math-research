import RobustWeights.Weights

/-! # A lower bound for each probability -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
open intervalIntegral
variable {X : Type*} [Fintype X] {d : X → X → ℝ} {a : ℝ}

theorem share_factor (m : Metric d) (x : X) (t : ℝ) :
    mass d t ≤ ((((Fintype.card X + 1)^2 / 4 : ℕ):ℝ)) * part d x t := by
  let b := block d t x
  let k := (univ \ b).card + 1
  have sum : mass d t ≤ k := by
    have q := sum_sdiff (f := fun y => part d y t) (subset_univ b)
    rw [block_mass m t x] at q
    have cmp := sum_le_sum (s := univ \ b) (fun i _ => part_bound d i t)
    simp only [sum_const,nsmul_eq_mul,mul_one] at cmp
    unfold mass k
    push_cast
    linarith
  have size : k+b.card = Fintype.card X+1 := by
    unfold k
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := card_le_univ b
    omega
  have prod : k*b.card ≤ (Fintype.card X+1)^2/4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4),← size]
    nlinarith [sq_nonneg ((k:ℤ)-b.card)]
  refine sum.trans ?_
  unfold part
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (card_pos d t x))).mpr (by exact_mod_cast prod)

theorem probability_floor (m : Metric d) (ha : 0 < a) (x : X) :
    1 ≤ (((Fintype.card X + 1)^2 / 4 : ℕ):ℝ) * weight d a x := by
  let : Nonempty X := ⟨x⟩
  let u := plan m ha
  let K : ℝ := (((Fintype.card X + 1)^2 / 4 : ℕ):ℝ)
  rw [formula m ha,share,← mul_div_assoc,le_div_iff₀ ha,one_mul]
  have q := integral_mono_on u.win.width.le (mass_int m u.B u.T)
    ((part_int d x u.B u.T).const_mul K) (fun t _ => share_factor m x t)
  rw [u.win.amount,integral_const_mul] at q
  exact q

end
end RobustWeights
