import TripleReports.LowerLip

/-!
# A lower bound on the modulus at a single dilation

A decoder optimal at radius `Q` must incur the local growth of the ambiguity
factor at `Q²`. Repeating the comparison at one fixed dilation also forces
the asymptotic cubic growth, even at small dilations.
-/

namespace TripleReports

variable {V : Type} {f : Target V} {F : ℝ → ℝ} {D : Report V → ArrayOn V}
  {Q t M : ℝ}

private theorem table_self_near {d : ArrayOn V} (hd : IsMetric d) {r : ℝ} (hr : 1 ≤ r) :
    ReportsNear r (table d) (table d) := by
  intro x y z xy xz yz
  have bound {a : ℝ} (pa : 0 < a) : Near r a a :=
    ⟨le_mul_of_one_le_left pa.le hr, le_mul_of_one_le_left pa.le hr⟩
  have pos := table_pos hd xy xz yz
  exact ⟨bound pos.1, bound pos.2⟩

/-- A bound at factor `t` iterates to a bound at `Q * t ^ n` from any exact table. -/
private theorem iterate_bound (hq : 1 ≤ Q) (ht : 1 ≤ t) (hm : 1 ≤ M)
    (acc : ∀ T d, IsMetric d → ReportsNear Q (table d) T →
      ∀ x y, Near (optimum F Q) (f d x y) (D T x y))
    (step : ∀ ⦃T U⦄, ReportsNear t T U → ∀ x y, Near M (D T x y) (D U x y))
    (n : ℕ) (d : ArrayOn V) (hd : IsMetric d) (T : Report V)
    (near : ReportsNear (Q * t ^ n) (table d) T) (x y : V) :
    Near (optimum F Q * M ^ n) (f d x y) (D T x y) := by
  induction n generalizing T with
  | zero =>
    rw [pow_zero, mul_one] at near ⊢
    exact acc T d hd near x y
  | succ n ih =>
    have prev := one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ ht (n := n))
    have next := one_le_mul_of_one_le_of_one_le prev ht
    rw [pow_succ, ← mul_assoc] at near ⊢
    obtain ⟨U, first, last⟩ := near.split_at hd next prev
    rw [mul_div_cancel_left₀ _ (zero_lt_one.trans_le prev).ne', max_eq_right ht] at last
    exact (ih U first).trans (step last x y)
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (zero_le_one.trans hm) n))
      (zero_le_one.trans hm)

/-- If powers of the cubic dilation are bounded by a constant times powers
of `M`, the cubic dilation itself cannot exceed `M`. -/
private theorem cubic_bound {C : ℝ} (hm : 1 ≤ M)
    (bound : ∀ n : ℕ, (t ^ n) ^ 3 ≤ C * M ^ n) : t ^ 3 ≤ M := by
  by_contra! lt
  have pos := zero_lt_one.trans_le hm
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt C ((one_lt_div pos).mpr lt)
  rw [div_pow, pow_right_comm] at big
  exact ((lt_div_iff₀ (pow_pos pos n)).mp big).not_ge (bound n)

/-- The modulus of a decoder optimal at a prescribed radius is bounded below
at every single factor `t`. There is no regularity assumption at other factors. -/
theorem Sharp.modulus_lower (s : Sharp f F) (cubic : ∀ r, 1 ≤ r → r ^ 3 ≤ F r)
    (hq : 1 ≤ Q) (ht : 1 ≤ t)
    (acc : ∀ T d, IsMetric d → ReportsNear Q (table d) T →
      ∀ x y, Near (optimum F Q) (f d x y) (D T x y))
    (step : ∀ ⦃T U⦄, ReportsNear t T U → ∀ x y, Near M (D T x y) (D U x y)) :
    max (t ^ 3) (F (Q * Q * t) / F (Q * Q)) ≤ M := by
  have qq := one_le_mul_of_one_le_of_one_le hq hq
  have hF := (one_le_pow₀ qq).trans (cubic _ qq)
  have hm : 1 ≤ M := by
    obtain ⟨d, _, x, y, ne, hd, _⟩ := s.exactPair 1 le_rfl
    have exactBound := acc _ _ hd (table_self_near hd hq) x y
    have pos := pos_of_mul_pos_right (((s.metric hd).pos x y ne).trans_le exactBound.1)
      (Real.sqrt_nonneg _)
    exact one_le_of_le_mul_right₀ pos (step (table_self_near hd ht) x y).1
  have powers (n : ℕ) : F (Q * Q * t ^ n) ≤ F (Q * Q) * M ^ n := by
    have radius := one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ ht (n := n))
    obtain ⟨d, e, x, y, ne, hd, he, agree, eq⟩ :=
      s.exactPair _ (one_le_mul_of_one_le_of_one_le radius hq)
    obtain ⟨T, p, q⟩ := common_report radius hq hd he agree
    have left := iterate_bound hq ht hm acc step n d hd T p x y
    have right := acc T e he q x y
    have pair := left.trans right.symm
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (zero_le_one.trans hm) n))
      (Real.sqrt_nonneg _)
    rw [mul_right_comm, optimum_mul_self hF] at pair
    rw [mul_right_comm Q Q]
    exact le_of_mul_le_mul_right (eq.ge.trans pair.1) ((s.metric he).pos x y ne)
  refine max_le (cubic_bound (C := F (Q * Q)) hm ?_) ?_
  · intro n
    have tn : 1 ≤ t ^ n := one_le_pow₀ ht
    have low := zero_le_one.trans tn
    exact (pow_le_pow_left₀ low (le_mul_of_one_le_left low qq) 3).trans
      ((cubic _ (one_le_mul_of_one_le_of_one_le qq tn)).trans (powers n))
  · apply (div_le_iff₀' (zero_lt_one.trans_le hF)).mpr
    simpa only [pow_one] using powers 1

theorem Sharp.full_modulus_lower (s : Sharp f fullFactor) (hq : 1 ≤ Q) (ht : 1 ≤ t)
    (acc : ∀ T d, IsMetric d → ReportsNear Q (table d) T →
      ∀ x y, Near (optimum fullFactor Q) (f d x y) (D T x y))
    (step : ∀ ⦃T U⦄, ReportsNear t T U → ∀ x y, Near M (D T x y) (D U x y)) :
    max (t ^ 3) (fullFactor (Q * Q * t) / fullFactor (Q * Q)) ≤ M :=
  s.modulus_lower (fun _ hr => le_add_of_nonneg_right (zero_le_one.trans hr)) hq ht acc step

theorem Sharp.clip_modulus_lower (s : Sharp f clipFactor) (hq : 1 ≤ Q) (ht : 1 ≤ t)
    (acc : ∀ T d, IsMetric d → ReportsNear Q (table d) T →
      ∀ x y, Near (optimum clipFactor Q) (f d x y) (D T x y))
    (step : ∀ ⦃T U⦄, ReportsNear t T U → ∀ x y, Near M (D T x y) (D U x y)) :
    max (t ^ 3) (clipFactor (Q * Q * t) / clipFactor (Q * Q)) ≤ M :=
  s.modulus_lower (fun _ hr => le_min (pow_le_pow_right₀ hr (by decide))
    (le_add_of_nonneg_right (zero_le_one.trans hr))) hq ht acc step

end TripleReports
