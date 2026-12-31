import Light.RadialPacking

namespace Light
open Filter
open scoped ENNReal

/-- Infimum over finite covers, so an unbounded covering number gives infinity. -/
noncomputable def coverRatio (X : Type*) [MetricSpace X] (t : ℝ) : ℝ≥0∞ :=
  ⨆ p : X, ⨆ R : ℝ, ⨆ (_ : 0 < R), ⨅ N : ℕ,
    ⨅ (_ : ∃ c : Fin N → X, ∀ z : X, dist p z < R → ∃ a, dist z (c a) < R/t),
      ENNReal.ofReal (N / (t * Real.log t))

variable {X : Type*} [MetricSpace X]

theorem radial_lipschitz (o : X) : LipschitzWith 1 (dist o) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using dist_dist_dist_le_right o x y

theorem radial_one_scale (g : Interpolates X) {t : ℝ} (ht : 512 ≤ t)
    (small : coverRatio X t < ENNReal.ofReal (1/1440)) (o : X) :
    Controls (dist o) (t/2) := by
  intro r hr E hE p q h
  by_contra! hq
  have tp : 0 < t := by linarith
  apply small.not_ge
  refine le_iSup_of_le p (le_iSup_of_le (t*r) (le_iSup_of_le (mul_pos tp hr) ?_))
  refine le_iInf fun N => le_iInf fun cov => ?_
  obtain ⟨c,hc⟩ := cov
  have hh := radial_packing g hE h hr ht (by linarith) c (by
    intro z hz
    obtain ⟨a,ha⟩ := hc z hz
    rw [mul_comm t r, mul_div_cancel_right₀ _ tp.ne'] at ha
    exact ⟨a,ha.le⟩)
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (mul_pos tp (Real.log_pos (by linarith)))]
  linarith

theorem radial_criterion (g : Interpolates X)
    (hg : liminf (coverRatio X) atTop = 0) : UniformRadial X := by
  have ex : ∃ t : ℝ, 512 ≤ t ∧ coverRatio X t < ENNReal.ofReal (1/1440) := by
    by_contra! hn
    have h : ENNReal.ofReal (1/1440) ≤ liminf (coverRatio X) atTop :=
      le_liminf_of_le (h := (eventually_ge_atTop (512:ℝ)).mono hn)
    rw [hg] at h
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).not_ge h
  obtain ⟨t,ht,hs⟩ := ex
  exact ⟨t/2, by linarith, fun o => ⟨radial_lipschitz o, radial_one_scale g ht hs o⟩⟩

theorem all_chain (g : Interpolates X) {r : ℝ} (hr : 0 < r) (p q : X) :
    Chain Set.univ r p q := by
  obtain ⟨n,hn⟩ := exists_nat_gt (dist p q / r)
  have h : dist p q < n*r := (div_lt_iff₀ hr).mp hn
  clear hn
  refine ⟨Set.mem_univ _, ?_⟩
  induction n generalizing q with
  | zero => simp only [Nat.cast_zero,zero_mul] at h; exact (dist_nonneg.not_gt h).elim
  | succ n ih =>
    by_cases he : dist p q ≤ r
    · exact Relation.ReflTransGen.refl.tail ⟨he, Set.mem_univ _⟩
    obtain ⟨z,hz,hz'⟩ := g q p r hr.le (by rw [dist_comm]; exact (not_le.mp he).le)
    rw [dist_comm q p, dist_comm z p] at hz'
    push_cast at h
    exact (ih z (by linarith)).tail ⟨by rw [dist_comm, hz], Set.mem_univ _⟩

theorem no_zero_dimensional_target [Nontrivial X] (g : Interpolates X)
    {Y : Type*} [MetricSpace Y] [Subsingleton Y] (f : X → Y) (C : ℝ) :
    ¬ Controls f C := by
  obtain ⟨p,q,hpq⟩ := exists_pair_ne X
  have hd := dist_pos.mpr hpq
  let r := dist p q / (|C|+1)
  have hr : 0 < r := by unfold r; positivity
  intro hc
  have h := hc r hr Set.univ (by
    intro x _ y _
    rw [Subsingleton.elim x y, dist_self]
    exact hr.le) p q (all_chain g hr p q)
  have h' : r * (|C|+1) = dist p q := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hr.le]

end Light
