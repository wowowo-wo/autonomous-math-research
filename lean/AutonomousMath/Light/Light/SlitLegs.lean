import Light.SlitDiamond

namespace Light.Slit
noncomputable section

/-- Both open legs are parametrized by displacement from their own tip. -/
def leg (ρ L : ℝ) (n i : ℕ) (left : Bool) (t : ℝ) : Point :=
  (if left then t else L-t, t * ((mark ρ L n i).2 / (L/2)))

variable {ρ L s t : ℝ} {n i j : ℕ} {left right : Bool}

theorem leg_mark (ρ : ℝ) (hl : 0 < L) (n i : ℕ) (left : Bool) :
    leg ρ L n i left (L/2) = mark ρ L n i := by
  ext
  · cases left <;> simp [leg,mark]; ring
  · exact mul_div_cancel₀ _ (half_pos hl).ne'

theorem slope (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n) (hi : i ≤ n) :
    |(mark ρ L n i).2/(L/2)| ≤ ρ/4 := by
  rw [abs_div,abs_of_pos (half_pos hl),div_le_iff₀ (half_pos hl)]
  exact (mark_width hp hl hn hi).trans_eq (by ring)

theorem leg_core (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n) (hi : i ≤ n)
    (left : Bool) (ht : 0 < t) (ht' : t ≤ L/2) :
    core ρ L (leg ρ L n i left t) := by
  have h : |t*((mark ρ L n i).2/(L/2))| < ρ*t := by
    rw [abs_mul,abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left (slope hp hl hn hi) ht.le).trans_lt ?_
    nlinarith
  cases left
  · simp only [leg, Bool.false_eq_true, ite_false, core, sub_sub_cancel,
      min_eq_right (show t ≤ L-t by linarith)]
    exact ⟨by linarith,by linarith,h⟩
  · simp only [leg, ite_true, core,min_eq_left (show t ≤ L-t by linarith)]
    exact ⟨ht,by linarith,h⟩

theorem leg_length (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n) (hi : i ≤ n)
    (left : Bool) (s t : ℝ) :
    let p := leg ρ L n i left s
    let q := leg ρ L n i left t
    gauge ρ (q.1-p.1) (q.2-p.2) = |t-s| := by
  simp only [leg,← sub_mul]
  have eq : |(if left then t else L-t) - (if left then s else L-s)| = |t-s| := by
    cases left
    · simp only [Bool.false_eq_true,ite_false]
      rw [show L-t-(L-s) = s-t by ring,abs_sub_comm]
    · rfl
  apply Eq.trans _ eq
  apply gauge_horiz hp
  rw [abs_mul, eq, mul_comm ρ]
  exact mul_le_mul_of_nonneg_left ((slope hp hl hn hi).trans (by linarith)) (abs_nonneg _)

/-- Interiors of distinct longitudinal edges do not meet. -/
theorem legs_disjoint (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n)
    (ht : t ∈ Set.Ioo 0 (L/2)) (hs : s ∈ Set.Ioo 0 (L/2))
    (h : leg ρ L n i left t = leg ρ L n j right s) :
    left = right ∧ i = j ∧ t = s := by
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  obtain ⟨ht,ht'⟩ := ht
  obtain ⟨hs,hs'⟩ := hs
  have e : left = right ∧ t = s := by
    cases left <;> cases right <;> simp [leg] at x ⊢ <;> linarith
  obtain ⟨rfl,rfl⟩ := e
  refine ⟨rfl,?_,rfl⟩
  simp only [leg,mark] at y
  have ex := mul_left_cancel₀ ht.ne' y
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ (show ρ*L/4 ≠ 0 by positivity)
  exact (div_left_inj₀ (by positivity : (n:ℝ) ≠ 0)).mp
    (add_left_cancel ((div_left_inj₀ (half_pos hl).ne').mp ex))

theorem bank_length (hp : 0 < ρ) (L s t : ℝ) (top : Bool) :
    let f := fun x : ℝ => if top then ρ*min x (L-x) else -(ρ*min x (L-x))
    gauge ρ (t-s) (f t - f s) = |t-s| := by
  intro f
  apply gauge_horiz hp
  have b : |min t (L-t)-min s (L-s)| ≤ |t-s| := by
    have e := le_abs_self (t-s)
    have g := neg_le_abs (t-s)
    rcases le_total t (L-t) with h|h <;> rcases le_total s (L-s) with k|k <;>
      simp only [min_eq_left h,min_eq_left k,min_eq_right h,min_eq_right k] <;>
      apply abs_le.mpr <;> constructor <;> linarith
  have e := mul_le_mul_of_nonneg_left b hp.le
  rw [← abs_of_pos hp,← abs_mul,mul_sub,abs_of_pos hp] at e
  cases top
  · simp only [f,Bool.false_eq_true,ite_false,neg_sub_neg]
    rw [abs_sub_comm]
    exact e
  · exact e

end
end Light.Slit
