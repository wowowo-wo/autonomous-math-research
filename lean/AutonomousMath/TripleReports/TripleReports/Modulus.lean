import TripleReports.UpperLip

/-! Sharp modulus of a decoder at a prescribed noise level. In multiplicative
coordinates the modulus is submultiplicative. -/
namespace TripleReports

structure Growth (F : ℝ → ℝ) : Prop where
  one : ∀ ⦃x⦄, 1 ≤ x → 1 ≤ F x
  mono : ∀ ⦃x y⦄, 1 ≤ x → x ≤ y → F x ≤ F y
  fifth : ∀ ⦃x t⦄, 1 ≤ x → 1 ≤ t → F (x*t) ≤ F x*t^5
  branch : ∀ ⦃x r⦄, 1 ≤ x → 1 ≤ r → F x*r^5 ≤ F (x*r) ∨
    ∀ ⦃s⦄, 1 ≤ s → F (x*r*s) ≤ F (x*r)*s^3

theorem full_growth : Growth fullFactor := by
  refine ⟨fun _ => one_le_fullFactor,fun _ _ => fullFactor_mono,?_,?_⟩
  · intro x t hx ht
    exact (fullFactor_mul hx ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht
      (by decide)) (zero_le_one.trans (one_le_fullFactor hx)))
  intro x r hx hr
  exact Or.inr fun _ => fullFactor_mul (one_le_mul_of_one_le_of_one_le hx hr)

theorem clip_growth : Growth clipFactor := by
  refine ⟨fun _ => one_le_clipFactor,fun _ _ => clipFactor_mono,fun _ _ => clipFactor_mul,?_⟩
  intro x r hx hr
  rcases le_total ((x*r)^5) (fullFactor (x*r)) with first|second
  · left
    rw [clipFactor,clipFactor,min_eq_left first,mul_pow]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (zero_le_one.trans hr) 5)
  right
  intro s hs
  rw [clipFactor,clipFactor,min_eq_right second]
  exact (min_le_right _ _).trans (fullFactor_mul (one_le_mul_of_one_le_of_one_le hx hr) hs)

noncomputable def modulus (F : ℝ → ℝ) (X t : ℝ) : ℝ :=
  max (t^3) (F (X*t) / F X)

noncomputable def charge (F : ℝ → ℝ) (Q A : ℝ) : ℝ :=
  optimum F Q * modulus F (Q*Q) (max 1 (A/Q))

variable {F : ℝ → ℝ} {X r s Q : ℝ}

theorem modulus_one_le (F : ℝ → ℝ) (X : ℝ) (hr : 1 ≤ r) : 1 ≤ modulus F X r :=
  (one_le_pow₀ hr).trans (le_max_left _ _)

theorem Growth.at_le (h : Growth F) (hx : 1 ≤ X) (r : ℝ) :
    F (X*r) ≤ F X * modulus F X r :=
  (div_le_iff₀' (zero_lt_one.trans_le (h.one hx))).mp (le_max_right _ _)

theorem Growth.mono_mod (h : Growth F) (hx : 1 ≤ X) (hr : 1 ≤ r) (rs : r ≤ s) :
    modulus F X r ≤ modulus F X s :=
  max_le_max (pow_le_pow_left₀ (zero_le_one.trans hr) rs 3)
    (div_le_div_of_nonneg_right (h.mono (one_le_mul_of_one_le_of_one_le hx hr)
      (mul_le_mul_of_nonneg_left rs (zero_le_one.trans hx))) (zero_le_one.trans (h.one hx)))

theorem Growth.submul (h : Growth F) (hx : 1 ≤ X) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    modulus F X (r*s) ≤ modulus F X r * modulus F X s := by
  have p := zero_le_one.trans (modulus_one_le F X hr)
  have q := zero_le_one.trans (modulus_one_le F X hs)
  refine max_le ?_ ((div_le_iff₀' (zero_lt_one.trans_le (h.one hx))).mpr ?_)
  · rw [mul_pow]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (pow_nonneg (zero_le_one.trans hs) _) p
  rcases h.branch hx hr with low|high
  · have k := le_of_mul_le_mul_left (low.trans (h.at_le hx r)) (zero_lt_one.trans_le (h.one hx))
    rw [mul_comm r s,← mul_assoc,mul_comm (modulus F X r),← mul_assoc]
    exact (h.fifth (one_le_mul_of_one_le_of_one_le hx hs) hr).trans
      (mul_le_mul (h.at_le hx s) k (pow_nonneg (zero_le_one.trans hr) _)
        (mul_nonneg (zero_le_one.trans (h.one hx)) q))
  rw [← mul_assoc,← mul_assoc]
  exact (high hs).trans (mul_le_mul (h.at_le hx r) (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans hs) _) (mul_nonneg (zero_le_one.trans (h.one hx)) p))

theorem Growth.charge_at (h : Growth F) (hq : 1 ≤ Q) :
    charge F Q Q = optimum F Q := by
  have pos := zero_lt_one.trans_le (h.one (one_le_mul_of_one_le_of_one_le hq hq))
  simp [charge,modulus,div_self (zero_lt_one.trans_le hq).ne',pos.ne']

theorem Growth.charge_le (h : Growth F) (hq : 1 ≤ Q) (A : ℝ) :
    1 ≤ charge F Q A := one_le_mul_of_one_le_of_one_le (one_le_optimum h.one hq)
      (modulus_one_le F _ (le_max_left _ _))

theorem Growth.feasible (h : Growth F) (hq : 1 ≤ Q) : Feasible F (charge F Q) := by
  intro A B ha hb
  let r := max 1 (A/Q)
  let s := max 1 (B/Q)
  have hr : 1 ≤ r := le_max_left _ _
  have hs : 1 ≤ s := le_max_left _ _
  have hx := one_le_mul_of_one_le_of_one_le hq hq
  have a : A ≤ Q*r := (div_le_iff₀' (zero_lt_one.trans_le hq)).mp (le_max_right _ _)
  have b : B ≤ Q*s := (div_le_iff₀' (zero_lt_one.trans_le hq)).mp (le_max_right _ _)
  have v := mul_le_mul a b (zero_le_one.trans hb) (zero_le_one.trans (ha.trans a))
  rw [mul_mul_mul_comm] at v
  rw [charge,charge,mul_mul_mul_comm,optimum_mul_self (h.one hx)]
  exact (h.mono (one_le_mul_of_one_le_of_one_le ha hb) v).trans
    ((h.at_le hx _).trans (mul_le_mul_of_nonneg_left (h.submul hx hr hs) (zero_le_one.trans (h.one hx))))

theorem Growth.charge_growth (h : Growth F) (hq : 1 ≤ Q) (A : ℝ) (hr : 1 ≤ r) :
    charge F Q (A*r) ≤ charge F Q A * modulus F (Q*Q) r := by
  have hx := one_le_mul_of_one_le_of_one_le hq hq
  have k : max 1 (A*r/Q) ≤ max 1 (A/Q)*r := by
    rw [mul_div_right_comm]
    exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hr)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hr))
  rw [charge,charge,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.mono_mod hx (le_max_left _ _) k).trans
    (h.submul hx (le_max_left _ _) hr)) (Real.sqrt_nonneg _)

theorem Sharp.best_modulus {V : Type} {f : Target V} (t : Sharp f F) (h : Growth F)
    (hq : 1 ≤ Q) :
    ∃ D : Report V → ArrayOn V, (∀ T, IsMetric (D T)) ∧
      (∀ T d, IsMetric d → ReportsNear Q (table d) T →
        ∀ x y, Near (optimum F Q) (f d x y) (D T x y)) ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → ∀ ⦃T U⦄, ReportsNear r T U →
        ∀ x y, Near (modulus F (Q*Q) r) (D T x y) (D U x y) := by
  obtain ⟨m,hm⟩ := metric_exists V
  choose D cert using t.estimate (S := fun r => 1 ≤ r) (fun _ a => a)
    (fun b _ => h.charge_le hq b) (h.feasible hq) hm
  refine ⟨D,fun T => (cert T).metric,?_,?_⟩
  · intro T d hd he x y
    rw [← h.charge_at hq]
    exact (cert T).accuracy Q hq d hd he x y
  intro r hr T U near x y
  have k := modulus_one_le F (Q*Q) hr
  exact ⟨(cert T).compare (cert U) hr near k (fun b _ => h.charge_growth hq b hr) x y,
    (cert U).compare (cert T) hr near.symm k (fun b _ => h.charge_growth hq b hr) x y⟩

end TripleReports
