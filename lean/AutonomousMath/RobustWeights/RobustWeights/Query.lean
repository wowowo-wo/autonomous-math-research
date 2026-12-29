import RobustWeights.QueryRun

/-! # A randomized lower bound on the equilateral input

With the random seed fixed, at most one of the unqueried possibilities
can be identified. Summing success probabilities counts this extra guess
once for the entire input family.
-/

namespace RobustWeights.Query
noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal

variable {X : Type*} [Fintype X] {a r : ℝ} {W : Rule X a}

/-- The empty set encodes the equilateral case. -/
def family (X : Type*) [Fintype X] : Finset (Finset X) :=
  insert ∅ (univ.powersetCard 2)

theorem card_family : (family X).card = (Fintype.card X).choose 2 + 1 := by
  have out : (∅ : Finset X) ∉ univ.powersetCard 2 := by simp
  simp [family, card_insert_of_notMem out, card_powersetCard]

private theorem count (ha : 0 < a) (h4 : 4 ≤ Fintype.card X)
    (read : ∀ P : Finset X, P.card = 2 → ∀ z : X → ℝ,
      Accurate (W.w (hidden a r P) univ) z → decode z = P) (B : Policy X) :
    (((family X).filter (fun P => Success W B (hidden a r P))).card : ℝ≥0∞) ≤
      cost B (flat a) + 1 := by
  by_cases term : ∃ qs z, Run B (flat a) [] qs z
  · obtain ⟨qs, z, trace⟩ := term
    have sub : (family X).filter (fun P => Success W B (hidden a r P)) ⊆
        insert (decode z) (queried qs) := by
      intro P h
      obtain ⟨hp, hs⟩ := mem_filter.mp h
      rcases mem_insert.mp hp with rfl | hp
      · have eq : hidden a r (∅ : Finset X) = flat a := by funext x y; simp [hidden, flat]
        rw [eq] at hs
        obtain ⟨_, _, run, good⟩ := hs
        rw [(trace.agree run (fun _ _ => rfl)).2, W.decode_flat ha h4 good]
        exact mem_insert_self ..
      · have h2 := (mem_powersetCard.mp hp).2
        exact mem_insert.mpr (detects h2 (read P h2) trace hs)
    have le := (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_queried qs) 1))
    rw [trace.cost_eq]
    exact_mod_cast le
  simp [cost, term]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Each outcome of the random seed fixes an adaptive policy. Only the success
events on the input metrics need to be measurable. -/
theorem randomized_general (ha : 0 < a) (h4 : 4 ≤ Fintype.card X) (B : Ω → Policy X)
    {p : ℝ} (correct : ∀ d, Ultra d →
      MeasurableSet {ω | Success W (B ω) d} ∧ p ≤ μ.real {ω | Success W (B ω) d}) :
    ENNReal.ofReal ((((Fintype.card X).choose 2 : ℝ) + 1) * p - 1) ≤
      ∫⁻ ω, cost (B ω) (flat a) ∂μ := by
  obtain ⟨r, hr, hra, read⟩ := W.identify ha h4
  let event (P : Finset X) := {ω | Success W (B ω) (hidden a r P)}
  let I (P : Finset X) := (event P).indicator (1 : Ω → ℝ≥0∞)
  have meas (P : Finset X) : MeasurableSet (event P) :=
    (correct _ (ultra_hidden hr hra.le _)).1
  have integrand (P : Finset X) (_ : P ∈ family X) : Measurable (I P) :=
    measurable_const.indicator (meas P)
  have prob (P : Finset X) : ENNReal.ofReal p ≤ ∫⁻ ω, I P ω ∂μ := by
    unfold I
    rw [lintegral_indicator_one (meas P)]
    exact (ENNReal.ofReal_le_ofReal (correct _ (ultra_hidden hr hra.le P)).2).trans_eq
      (ofReal_measureReal (measure_ne_top μ (event P)))
  have one_seed (ω : Ω) : (∑ P ∈ family X, I P ω) ≤ cost (B ω) (flat a) + 1 := by
    simp only [I, Set.indicator, Pi.one_apply, event, Set.mem_ofPred_eq]
    rw [sum_boole]
    exact count ha h4 read (B ω)
  rw [ENNReal.ofReal_sub _ (by norm_num), tsub_le_iff_right, ENNReal.ofReal_one]
  calc
    _ = ∑ _P ∈ family X, ENNReal.ofReal p := by
      rw [sum_const, nsmul_eq_mul, card_family, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num), ENNReal.ofReal_natCast,
        ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ P ∈ family X, ∫⁻ ω, I P ω ∂μ := sum_le_sum fun P _ => prob P
    _ = ∫⁻ ω, ∑ P ∈ family X, I P ω ∂μ := (lintegral_finsetSum _ integrand).symm
    _ ≤ ∫⁻ ω, cost (B ω) (flat a) + 1 ∂μ := lintegral_mono one_seed
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const]; simp

/-- At success probability two thirds the expected query count is at least
`(2 * choose n 2 - 1) / 3`, already on the equilateral input. -/
theorem randomized (ha : 0 < a) (h4 : 4 ≤ Fintype.card X) (B : Ω → Policy X)
    (correct : ∀ d, Ultra d → MeasurableSet {ω | Success W (B ω) d} ∧
      2 / 3 ≤ μ.real {ω | Success W (B ω) d}) :
    ENNReal.ofReal ((2 * ((Fintype.card X).choose 2 : ℝ) - 1) / 3) ≤
      ∫⁻ ω, cost (B ω) (flat a) ∂μ := by
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (randomized_general ha h4 B correct)

end
end RobustWeights.Query
