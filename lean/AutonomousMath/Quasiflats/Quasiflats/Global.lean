import Quasiflats.Displacement
import Quasiflats.Rounding

/-! # From finitely many increments to a refined lattice

Every long displacement is a multiple of a short one up to an integer
remainder. The remainder splits into steps with coordinates in {-1,0,1}.
An upper bound on all increments then gives a lower bound on each of them
by completing a period.
-/

namespace Quasiflats.Action
open Finset

variable {n q : ℕ} {X : Type*} {A : Action n X} {F : L n → X}
    {ε a R T : ℝ} {v w : L n}

private theorem add_cost (c : A.Cost F v R) (e : A.Cost F w T) :
    A.Cost F (v + w) (R + T) := by
  intro u
  rw [← add_assoc]
  exact (A.tri _ (F (u + v)) _).trans (add_le_add (c u) (e (u + v)))

private theorem repeat_cost (c : A.Cost F v R) (k : ℕ) :
    A.Cost F (k • v) (k * R) := by
  induction k with
  | zero => intro u; simp [A.diag]
  | succ k ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact add_cost ih c

private theorem box_cost (h : ∀ z : L n, (∀ i, |z i| ≤ 1) → A.Cost F z R)
    (k : ℕ) (z : L n) (hz : ∀ i, |z i| ≤ (k : ℤ)) :
    A.Cost F z (k * R) := by
  induction k generalizing z with
  | zero =>
    have ez : z = 0 := by
      funext i
      simpa using hz i
    intro u
    simp [ez, A.diag]
  | succ k ih =>
    let b : L n := fun i => max (-1) (min 1 (z i))
    have hb : ∀ i, |b i| ≤ 1 := by
      intro i
      simp only [b, abs_le]
      omega
    have he : ∀ i, |(z - b) i| ≤ (k : ℤ) := by
      intro i
      have hi := abs_le.mp (hz i)
      simp only [Pi.sub_apply, b, abs_le]
      omega
    have hc := add_cost (ih _ he) (h b hb)
    rw [sub_add_cancel] at hc
    rw [Nat.cast_succ, add_mul, one_mul]
    exact hc

private theorem tolerance (S : Finset (L n)) (f : L n → ℝ)
    (h : ∀ v, v ≠ 0 → 0 < f v) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ v ∈ S, v ≠ 0 → δ ≤ f v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨a, ha, le_rfl, by simp⟩
  | @insert v S _ ih =>
    obtain ⟨d, hd, hda, hs⟩ := ih
    by_cases hv : v = 0
    · refine ⟨d, hd, hda, ?_⟩
      intro u hu h0
      exact hs u ((mem_insert.mp hu).resolve_left (fun e => h0 (e.trans hv))) h0
    refine ⟨min d (f v), lt_min hd (h v hv), (min_le_left _ _).trans hda, ?_⟩
    intro u hu h0
    rcases mem_insert.mp hu with rfl | hu
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (hs u hu h0)

private theorem long_bound (s : Size A.tau) (hq : (0 : ℝ) < q) (ha : 0 < a)
    (hr : 0 < R) (hs : 2 * total A.tau ≤ R) (he : 6 * (total A.tau + 1) ≤ R * a)
    (unit : ∀ z, A.tau z ≤ R → A.Cost F z ((A.tau z + 1) / q))
    (hv : R < A.tau v) :
    A.Cost F v ((1 + a) * (A.tau v / q)) := by
  let k := ⌈2 * A.tau v / R⌉₊
  have lo : 2 * A.tau v ≤ (k : ℝ) * R := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hi : (k : ℝ) * R ≤ 3 * A.tau v := by
    have lt : (k : ℝ) - 1 < 2 * A.tau v / R := by
      rw [sub_lt_iff_lt_add]
      exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) (s.nn _)) hr.le)
    linarith [(lt_div_iff₀ hr).mp lt]
  have hk : 0 < k := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, Nat.cast_zero] at lo
    linarith
  obtain ⟨w,z,ev,hz⟩ := divide v k hk
  have est : (k : ℝ) * A.tau w ≤ A.tau v + k * total A.tau := by
    have l := s.add v (-z)
    rw [show v + -z = k • w by rw [ev, add_neg_cancel_right], s.neg, s.hom] at l
    exact l.trans (add_le_add_right (s.box z k hz) _)
  have hw : A.tau w ≤ R := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)]
  have hb (b : L n) (hb : ∀ i, |b i| ≤ 1) :
      A.Cost F b ((total A.tau + 1) / q) := by
    have bnd : A.tau b ≤ total A.tau := by
      simpa using s.box b 1 (by simpa using hb)
    intro u
    refine (unit b (bnd.trans (by linarith)) u).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  have path := add_cost (repeat_cost (unit _ hw) k) (box_cost hb k z hz)
  rw [← ev] at path
  intro u
  refine (path u).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_le_div_iff_of_pos_right hq]
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hi ha.le]

private theorem period_lower (s : Size A.tau) (hq : 0 < q) (he : 0 < ε)
    (p : A.Period q F)
    (upper : ∀ v, A.Cost F v ((1 + ε / q) * (A.tau v / q))) (u v : L n) :
    (1 - ε) * (A.tau v / q) ≤ A.d (F u) (F (u + v)) := by
  let r := q - 1
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have er : (r : ℝ) = (q : ℝ) - 1 := by
    simp [r, Nat.cast_sub hq]
  have lo := A.tau_le v (F u)
  rw [← p u v, show u + q • v = u + v + r • v by
    conv_lhs => rw [show q = r + 1 by unfold r; omega, succ_nsmul]
    abel] at lo
  have h := lo.trans (A.tri _ (F (u + v)) _)
  have hc := repeat_cost (upper v) r (u + v)
  rw [er] at hc
  have eq₁ := mul_div_cancel₀ (A.tau v) hq'.ne'
  have eq₂ := congrArg (fun x => x * (A.tau v / q)) (mul_div_cancel₀ ε hq'.ne')
  have nn := mul_nonneg (div_nonneg he.le hq'.le) (div_nonneg (s.nn v) hq'.le)
  linarith

/-- Simultaneous control of finitely many increments suffices to obtain
two-sided bounds on every pair of the refined lattice. -/
theorem refined (A : Action n X) (s : Size A.tau) (hq : 0 < q) (he : 0 < ε)
    (small : ε ≤ 1 / 2)
    (smooth : ∀ (S : Finset (L n)) {δ : ℝ}, 0 < δ →
      ∃ F : L n → X, A.Period q F ∧ ∀ v ∈ S, A.Cost F v (A.tau v / q + δ))
    (pos : ∀ v, v ≠ 0 → 0 < A.tau v) :
    ∃ F : L n → X, A.Period q F ∧ ∀ u v,
      (1 - ε) * (A.tau (u - v) / q) ≤ A.d (F u) (F v) ∧
      A.d (F u) (F v) ≤ (1 + ε / q) * (A.tau (u - v) / q) := by
  classical
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let a := ε / q
  have ha : 0 < a := div_pos he hq'
  have a1 : a ≤ 1 := by
    have l : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact (div_le_iff₀ hq').mpr (by linarith)
  let R := 6 * (total A.tau + 1) / a
  have nn : 0 ≤ total A.tau := Finset.sum_nonneg fun _ _ => s.nn _
  have hr : 0 < R := div_pos (by linarith) ha
  have e : R * a = 6 * (total A.tau + 1) := div_mul_cancel₀ _ ha.ne'
  have hs : 2 * total A.tau ≤ R := by linarith [mul_le_mul_of_nonneg_left a1 hr.le]
  let S := (s.finite R).toFinset
  obtain ⟨δ, hδ, h1, h2⟩ := tolerance S (fun v => a * (A.tau v / q))
    (fun v hv => mul_pos ha (div_pos (pos v hv) hq')) (one_div_pos.mpr hq')
  obtain ⟨F,p,hF⟩ := smooth S hδ
  have unit (v : L n) (hv : A.tau v ≤ R) : A.Cost F v ((A.tau v + 1) / q) := by
    intro u
    refine (hF v ((s.finite R).mem_toFinset.mpr hv) u).trans ?_
    rw [add_div]
    exact add_le_add_right h1 _
  have upper (v : L n) : A.Cost F v ((1 + ε / q) * (A.tau v / q)) := by
    rcases le_or_gt (A.tau v) R with hv | hv
    · by_cases h : v = 0
      · intro u
        simp [h, s.zero, A.diag]
      have hm : v ∈ S := (s.finite R).mem_toFinset.mpr hv
      intro u
      refine (hF _ hm u).trans ?_
      rw [add_mul, one_mul]
      exact add_le_add_right (h2 _ hm h) _
    exact long_bound s hq' ha hr hs e.ge unit hv
  refine ⟨F, p, fun u v => ?_⟩
  have l := period_lower s hq he p upper v (u - v)
  have h := upper (u - v) v
  rw [add_sub_cancel] at l h
  rw [A.symm (F u) (F v)]
  exact ⟨l, h⟩

end Quasiflats.Action
