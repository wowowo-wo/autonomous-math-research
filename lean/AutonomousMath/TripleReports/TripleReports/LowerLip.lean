import TripleReports.Lip

/-!
# Necessary stability of optimal decoders

An estimator optimal at radius `Q` and stable with exponent `L` automatically
meets the penalty bound at every radius. Interpolate the noisy report with
the true one to separate the prescribed accuracy from the stability cost.
The argument requires only that the decoder output be a metric.
-/

namespace TripleReports

variable {V : Type} {f : Target V} {F : ℝ → ℝ} {Q A L : ℝ}

private theorem split_coordinate {a b : ℝ} (hq : 1 ≤ Q) (ha : 1 ≤ A)
    (pa : 0 < a) (h : Near A a b) :
    Near Q a (min (Q * a) (max 1 (A / Q) * b)) ∧
      Near (max 1 (A / Q)) b (min (Q * a) (max 1 (A / Q) * b)) := by
  have pb := pos_of_mul_pos_right (pa.trans_le h.1) (zero_le_one.trans ha)
  have bound : A ≤ Q * max 1 (A / Q) :=
    (div_le_iff₀' (zero_lt_one.trans_le hq)).mp (le_max_right _ _)
  exact intermediate hq (le_max_left _ _) pa pb
    ⟨h.1.trans (mul_le_mul_of_nonneg_right bound pb.le),
      h.2.trans (mul_le_mul_of_nonneg_right bound pa.le)⟩

/-- Every report within a factor `A` of a true table can be reached in two
steps of factors `Q` and `max 1 (A / Q)`. -/
theorem ReportsNear.split_at {d : ArrayOn V} {T : Report V}
    (h : ReportsNear A (table d) T) (hd : IsMetric d) (ha : 1 ≤ A) (hq : 1 ≤ Q) :
    ∃ U, ReportsNear Q (table d) U ∧ ReportsNear (max 1 (A / Q)) U T := by
  let B := max 1 (A / Q)
  let U : Report V := fun x y z =>
    (min (Q * (table d x y z).1) (B * (T x y z).1),
     min (Q * (table d x y z).2) (B * (T x y z).2))
  have coord (x y z : V) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :=
    let pos := table_pos hd xy xz yz
    let near := h x y z xy xz yz
    And.intro (split_coordinate hq ha pos.1 near.1) (split_coordinate hq ha pos.2 near.2)
  refine ⟨U, ?_, ?_⟩
  · intro x y z xy xz yz
    have c := coord x y z xy xz yz
    exact ⟨c.1.1, c.2.1⟩
  · intro x y z xy xz yz
    have c := coord x y z xy xz yz
    exact ⟨c.1.2.symm, c.2.2.symm⟩

/-- Stability turns prescribed-radius optimality into a simultaneous bound
for the same decoder. -/
theorem OptimalLip.simultaneous_penalty (opt : OptimalLip f F Q L) (hq : 1 ≤ Q) :
    Simultaneous f (penalty F Q L) := by
  obtain ⟨D, metric, stable, accurate⟩ := opt
  refine ⟨D, metric, ?_⟩
  intro T A ha d hd near x y
  obtain ⟨U, p, r⟩ := near.split_at hd ha hq
  have step := stable (le_max_left _ _) r x y
  exact (accurate U d hd p x y).trans step (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

/-- A negative exponent would violate stability on a report paired with itself. -/
theorem Sharp.stable_nonneg (s : Sharp f F) (opt : OptimalLip f F Q L) : 0 ≤ L := by
  obtain ⟨_, _, x, y, ne, _⟩ := s.exactPair 1 le_rfl
  obtain ⟨D, metric, stable, _⟩ := opt
  let T : Report V := fun _ _ _ => (1, 1)
  have near : ReportsNear 2 T T := by
    intro u v w _ _ _
    norm_num [Near, T]
  have low := one_le_of_le_mul_right₀ ((metric T).pos x y ne)
    (stable (by norm_num) near x y).1
  exact le_of_not_gt fun neg =>
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) neg).not_ge low

private theorem factor_lower (s : Sharp f F) (ha : 1 ≤ A) : 1 ≤ F A := by
  obtain ⟨d, _, x, y, ne, hd, _⟩ := s.exactPair 1 le_rfl
  have self : Agree A d d := by
    apply table_near.mp
    intro u v w uv uw vw
    have bound {a : ℝ} (pa : 0 < a) : Near A a a :=
      ⟨le_mul_of_one_le_left pa.le ha, le_mul_of_one_le_left pa.le ha⟩
    have pos := table_pos hd uv uw vw
    exact ⟨bound pos.1, bound pos.2⟩
  exact one_le_of_le_mul_right₀ ((s.metric hd).pos x y ne) (s.upper ha hd hd self x y)

/-- Sharpness forces the two-radius inequality for every optimal stable decoder. -/
theorem Sharp.penalty_necessary (s : Sharp f F) (hq : 1 ≤ Q) (opt : OptimalLip f F Q L) :
    Feasible F (penalty F Q L) := by
  have hF := factor_lower s (one_le_mul_of_one_le_of_one_le hq hq)
  have hg := one_le_penalty hF (s.stable_nonneg opt)
  exact (s.simultaneous_iff (fun a _ => hg a)).mp (opt.simultaneous_penalty hq)

theorem Sharp.full_lip_lower (s : Sharp f fullFactor) (hq : 1 ≤ Q)
    (opt : OptimalLip f fullFactor Q L) : 3 ≤ L :=
  (feasible_penalty_full_iff hq).mp (s.penalty_necessary hq opt)

theorem Sharp.clip_lip_lower (s : Sharp f clipFactor) (hq : 1 ≤ Q)
    (opt : OptimalLip f clipFactor Q L) : clipExponent Q ≤ L :=
  (feasible_penalty_clip_iff hq).mp (s.penalty_necessary hq opt)

end TripleReports
