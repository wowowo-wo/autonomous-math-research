import TripleReports.Recovery

/-! Exactness on noise-free data and the transition in the error factor. -/
namespace TripleReports

variable {V : Type} {f : Target V} {F : ℝ → ℝ} {Q K : ℝ} {n : ℕ}

def ExactAt (f : Target V) (Q K : ℝ) : Prop :=
  ∃ D : Report V → ArrayOn V, (∀ T, IsMetric (D T)) ∧
    (∀ d, IsMetric d → D (table d) = f d) ∧
    ∀ T d, IsMetric d → ReportsNear Q (table d) T →
      ∀ x y, Near K (f d x y) (D T x y)

theorem Sharp.exact_lower (s : Sharp f F) (hq : 1 ≤ Q)
    (h : ExactAt f Q K) : F Q ≤ K := by
  obtain ⟨D,_,fit,acc⟩ := h
  obtain ⟨d,e,x,y,ne,hd,he,reports,eq⟩ := s.exactPair Q hq
  have v := (acc (table e) d hd reports x y).1
  rw [fit _ he,eq] at v
  exact le_of_mul_le_mul_right v ((s.metric he).pos x y ne)

theorem exact_clip_optimum (hn : 5 ≤ n) (hq : 1 ≤ Q) :
    ExactAt (clip : Target (Fin n)) Q K ↔ clipFactor Q ≤ K := by
  refine ⟨(clipped_sharp hn).exact_lower hq,fun bound => ?_⟩
  obtain ⟨D,hD,acc⟩ := simultaneous_clip hn
  refine ⟨D,hD,?_,?_⟩
  · intro d hd
    have self : ReportsNear 1 (table d) (table d) := by
      intros x y z _ _ _
      simp [Near]
    funext x y
    have solve := acc _ 1 le_rfl d hd self x y
    have one : clipFactor 1 = 1 := by norm_num [clipFactor, fullFactor]
    rw [one] at solve
    exact le_antisymm (by simpa using solve.2) (by simpa using solve.1)
  intro T d hd he x y
  have sol := acc T Q hq d hd he x y
  exact ⟨sol.1.trans (mul_le_mul_of_nonneg_right bound ((hD T).nonneg x y)),
    sol.2.trans (mul_le_mul_of_nonneg_right bound (((clipped_sharp hn).metric hd).nonneg x y))⟩

theorem square_test (hq : 1 ≤ Q) :
    fullFactor (Q*Q) < (Q*Q)^5 ↔ (1 + Real.sqrt 5)/2 < Q^4 := by
  have p : 0 < Q*Q := mul_pos (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hq)
  have t : fullFactor (Q*Q) = Q*Q * (Q^4+1) := by unfold fullFactor; ring
  rw [t,show (Q*Q)^5 = Q*Q * (Q^4)^2 by ring, mul_lt_mul_iff_right₀ p]
  have h : 0 < 2*Q^4-1 + Real.sqrt 5 := by
    linarith [one_le_pow₀ (n := 4) hq, Real.sqrt_nonneg 5]
  have e : (2*Q^4-1 - Real.sqrt 5) * (2*Q^4-1 + Real.sqrt 5) =
      4 * ((Q^4)^2 - (Q^4+1)) := by
    rw [mul_comm, ← sq_sub_sq,Real.sq_sqrt (by norm_num)]
    ring
  constructor
  · intro ht
    have pos := pos_of_mul_pos_left (show 0 < (2*Q^4-1 - Real.sqrt 5) *
      (2*Q^4-1 + Real.sqrt 5) by rw [e]; linarith) h.le
    linarith
  intro ht
  have pos := mul_pos (show 0 < 2*Q^4-1 - Real.sqrt 5 by linarith) h
  rw [e] at pos
  linarith

theorem exact_cost_increases (hq : 1 ≤ Q) :
    optimum clipFactor Q < clipFactor Q ↔ (1+Real.sqrt 5)/2 < Q^4 := by
  rw [← square_test hq]
  have pos := zero_lt_one.trans_le hq
  constructor
  · intro h
    by_contra! h'
    unfold optimum clipFactor at h
    rw [min_eq_left h',mul_pow,Real.sqrt_mul_self (pow_nonneg pos.le 5)] at h
    exact (min_le_left _ _).not_gt h
  intro h
  unfold optimum clipFactor
  rw [min_eq_right h.le]
  apply lt_min
  · apply (Real.sqrt_lt' (by positivity)).mpr
    rwa [sq,← mul_pow]
  · have f := zero_lt_one.trans_le (one_le_fullFactor hq)
    apply (Real.sqrt_lt' f).mpr
    unfold fullFactor
    nlinarith [show 0 < Q^4 by positivity]

end TripleReports
