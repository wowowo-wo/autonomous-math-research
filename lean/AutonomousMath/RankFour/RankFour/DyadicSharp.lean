import RankFour.DyadicBound

/-! Sharpness of the dimension threshold when the witness dimension is twice an odd prime. -/

namespace RankFour.Signed

variable {p : ℕ}

private theorem off_center (hp : p.Prime) {k : ℕ} (hk : Odd k) (hle : k ≤ 2*p)
    (hne : k ≠ p) : 2*p ∣ (2*p).choose k := by
  have hpk : ¬p ∣ k := by
    rintro ⟨q,rfl⟩
    have hq : q ≤ 2 := Nat.le_of_mul_le_mul_left (by rwa [mul_comm p 2]) hp.pos
    interval_cases q
    · simp at hk
    · simp at hne
    · rw [Nat.odd_iff] at hk
      omega
  apply ((Nat.coprime_two_left.mpr hk).mul_left
    (hp.coprime_iff_not_dvd.mpr hpk)).dvd_of_dvd_mul_right
  generalize 2*p = d
  cases k with
  | zero => simp at hk
  | succ k =>
    cases d with
    | zero => simp
    | succ d =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left (dvd_refl _) _

/-- All the noncentral odd coefficients are redundant generators. -/
theorem twice_prime_generators (hp : p.Prime) (ho : Odd p) (n : ℕ) :
    n ∈ AddSubmonoid.closure {x | ∃ k, Odd k ∧ k ≤ 2*p ∧ x = (2*p).choose k} ↔
      ∃ a b : ℕ, n = a*(2*p) + b*(2*p).choose p := by
  have h := hp.two_le
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction_left with
    | zero => exact ⟨0, 0, by simp⟩
    | add_left x hx z _ ih =>
      obtain ⟨a,b,rfl⟩ := ih
      obtain ⟨k,hk,hle,rfl⟩ := hx
      by_cases he : k = p
      · exact ⟨a,b+1, by rw [he, add_mul, one_mul]; omega⟩
      obtain ⟨q,hq⟩ := off_center hp hk hle he
      exact ⟨q+a,b,by rw [hq, add_mul, mul_comm q, add_assoc]⟩
  · rintro ⟨a,b,rfl⟩
    let M := AddSubmonoid.closure {x | ∃ k, Odd k ∧ k ≤ 2*p ∧ x = (2*p).choose k}
    have h₁ : 2*p ∈ M := AddSubmonoid.subset_closure ⟨1,odd_one,by omega,by simp⟩
    have h₂ : (2*p).choose p ∈ M := AddSubmonoid.subset_closure ⟨p,ho,by omega,rfl⟩
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      M.add_mem (M.nsmul_mem h₁ a) (M.nsmul_mem h₂ b)

/-- The last missing even number is exactly the equality case of the uniform bound. -/
theorem twice_prime_sharp (hp : p.Prime) (ho : Odd p) :
    let B := (2*p).choose p
    let n := (p-1)*B - 2*p
    0 < n ∧ 2 ∣ n ∧ n + 2*p = (p-1)*B ∧
      n ∉ AddSubmonoid.closure {x | ∃ k, Odd k ∧ k ≤ 2*p ∧ x = (2*p).choose k} := by
  intro B n
  have h3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  have hB : 2*p ≤ B := by
    simpa [B] using Nat.choose_le_middle 1 (2*p)
  have hpos : 2*p < (p-1)*B := by
    have := Nat.mul_le_mul_right B (show 2 ≤ p-1 by omega)
    omega
  have even : 2 ∣ B := by
    simpa using two_pow_dvd_choose (a := 1) (d := 2*p) (by simp) ho
  have eq : n + 2*p = (p-1)*B := Nat.sub_add_cancel hpos.le
  refine ⟨Nat.sub_pos_of_lt hpos, Nat.dvd_sub (dvd_mul_of_dvd_right even _)
    (dvd_mul_right _ _), eq, ?_⟩
  rw [twice_prime_generators hp ho]
  rintro ⟨a,b,h⟩
  change n = a*(2*p) + b*B at h
  have hb : b < p-1 := by
    by_contra! hle
    have := Nat.mul_le_mul_right B hle
    omega
  let : Fact p.Prime := ⟨hp⟩
  have lucas : B ≡ 2 [MOD p] := by
    simpa [B, mul_comm p 2] using Choose.choose_mul_mul_modEq_choose_nat
      (a := 2) (b := 1) (p := p)
  have cop : p.Coprime B := hp.coprime_iff_not_dvd.mpr
    (mt (lucas.dvd_iff (dvd_refl _)).mp (Nat.not_dvd_of_pos_of_lt (by omega) h3))
  have em : b*B ≡ (p-1)*B [MOD p] := by
    rw [← eq, h]
    simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
  have e := Nat.ModEq.cancel_right_of_coprime cop em
  exact hb.ne (e.eq_of_lt_of_lt (by omega) (by omega))

end RankFour.Signed
