import TripleReports.Lip

/-! A scalar growth estimate gives the same modulus for the metric returned
by the supremum construction, including on inconsistent tables. -/
namespace TripleReports

variable {V : Type} {f : Target V} {F g : ℝ → ℝ} {A Q L : ℝ}
  {T U : Report V} {m₀ m n : ArrayOn V}

theorem Fits.transport (fit : Fits (fun r => 1 ≤ r) T)
    (ha : 1 ≤ A) (near : ReportsNear A T U) : Fits (fun r => 1 ≤ r) U := by
  obtain ⟨b,d,hb,hd,h⟩ := fit
  exact ⟨b*A,d,one_le_mul_of_one_le_of_one_le hb ha,hd,
    h.trans near (zero_le_one.trans hb) (zero_le_one.trans ha)⟩

theorem Estimate.compare (l : Estimate f (fun r => 1 ≤ r) g m₀ T m)
    (r : Estimate f (fun r => 1 ≤ r) g m₀ U n) (ha : 1 ≤ A) (near : ReportsNear A T U)
    {K : ℝ} (hk : 1 ≤ K) (p : ∀ b, 1 ≤ b → g (b*A) ≤ g b * K)
    (x y : V) : m x y ≤ K * n x y := by
  by_cases fit : Fits (fun r => 1 ≤ r) T
  · apply l.least fit
    intro b hb d hd h
    have sol := r.accuracy _ (one_le_mul_of_one_le_of_one_le hb ha) d hd
      (h.trans near (zero_le_one.trans hb) (zero_le_one.trans ha)) x y
    rw [← mul_assoc]
    exact sol.1.trans (mul_le_mul_of_nonneg_right (p b hb) (r.metric.nonneg x y))
  have nf : ¬ Fits (fun r => 1 ≤ r) U := fun u => fit (u.transport ha near.symm)
  rw [l.fallback fit,← r.fallback nf]
  exact le_mul_of_one_le_left (r.metric.nonneg x y) hk

theorem Sharp.stable_decoder (s : Sharp f F) (hg : ∀ b, 1 ≤ b → 1 ≤ g b)
    (feas : Feasible F g) (hl : 0 ≤ L)
    (grow : ∀ b t : ℝ, 1 ≤ b → 1 ≤ t → g (b*t) ≤ g b * t^L) :
    ∃ D : Report V → ArrayOn V, (∀ T, IsMetric (D T)) ∧ Stable D L ∧
      ∀ T (b : ℝ), 1 ≤ b → ∀ d, IsMetric d → ReportsNear b (table d) T →
      ∀ x y, Near (g b) (f d x y) (D T x y) := by
  obtain ⟨m,hm⟩ := metric_exists V
  choose D h using s.estimate (S := fun r => 1 ≤ r) (fun _ a => a) hg feas hm
  refine ⟨D,fun T => (h T).metric,?_,fun T => (h T).accuracy⟩
  intro t ht T U near x y
  have k := Real.one_le_rpow ht hl
  exact ⟨(h T).compare (h U) ht near k (fun b hb => grow b t hb ht) x y,
    (h U).compare (h T) ht near.symm k (fun b hb => grow b t hb ht) x y⟩

theorem Sharp.optimal_lip (s : Sharp f F) (hq : 1 ≤ Q) (hl : 0 ≤ L)
    (hF : 1 ≤ F (Q*Q)) (feas : Feasible F (penalty F Q L)) :
    OptimalLip f F Q L := by
  obtain ⟨D,hD,stable,acc⟩ := s.stable_decoder (fun a _ => one_le_penalty hF hl a) feas hl
    (fun _ _ _ ht => penalty_le_of_le_mul F hq hl ht le_rfl)
  refine ⟨D,hD,stable,?_⟩
  intro T d hd p x y
  simpa only [penalty_at F hq L] using acc T Q hq d hd p x y

end TripleReports
