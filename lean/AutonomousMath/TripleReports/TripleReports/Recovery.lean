import TripleReports.Comparison
import TripleReports.Examples
import TripleReports.UpperLip
import TripleReports.LowerLip

/-! Exact recovery factors and optimal global Lipschitz constants. -/
namespace TripleReports

variable {n : ℕ} {Q K L : ℝ} {g : ℝ → ℝ}

theorem clip_metric {V : Type} [Fintype V] (hn : 5 ≤ Fintype.card V)
    {d : ArrayOn V} (hd : IsMetric d) : IsMetric (clip d) :=
  ⟨clip_nonneg hn hd.nonneg,clip_self hn hd.nonneg hd.refl,clip_pos hn hd.nonneg hd.pos,
   clip_symm hd.symm,clip_triangle hn hd.nonneg hd.symm hd.triangle⟩

theorem full_sharp (hn : 5 ≤ n) : Sharp (id : Target (Fin n)) fullFactor := by
  have hn' : 5 ≤ Fintype.card (Fin n) := by simpa
  exact ⟨fun _ hd => hd,fun _ hr _ _ hd he h => full_comparison hn' hr hd he h,
    Examples.full n hn⟩

theorem clipped_sharp (hn : 5 ≤ n) : Sharp (clip : Target (Fin n)) clipFactor := by
  have hn' : 5 ≤ Fintype.card (Fin n) := by simpa
  exact ⟨fun _ => clip_metric hn',fun _ hr _ _ hd he h => clip_comparison hn' hr hd he h,
    Examples.clipped n hn⟩

theorem Sharp.at_radius {V : Type} {f : Target V} {F : ℝ → ℝ}
    (s : Sharp f F) (hq : 1 ≤ Q) (hk : 1 ≤ K) :
    AtRadius f Q K ↔ optimum F Q ≤ K := by
  constructor
  · intro h
    apply Real.sqrt_le_iff.mpr
    rw [pow_two]
    exact ⟨zero_le_one.trans hk,s.necessary (S := fun A => A = Q)
      (fun _ a => hq.trans a.ge) (fun _ _ => hk) h Q Q rfl rfl⟩
  intro h
  have p := (Real.sqrt_le_iff.mp h).2
  rw [pow_two] at p
  apply s.sufficient
  · rintro _ rfl; exact hq
  · exact fun _ _ => hk
  · rintro _ _ rfl rfl; exact p

theorem full_optimum (hn : 5 ≤ n) (hq : 1 ≤ Q) (hk : 1 ≤ K) :
    AtRadius (id : Target (Fin n)) Q K ↔ Real.sqrt (Q^6 + Q^2) ≤ K := by
  rw [(full_sharp hn).at_radius hq hk]
  unfold optimum fullFactor
  rw [← sq Q, ← pow_mul]

theorem clip_optimum (hn : 5 ≤ n) (hq : 1 ≤ Q) (hk : 1 ≤ K) :
    AtRadius (clip : Target (Fin n)) Q K ↔ min (Q^5) (Real.sqrt (Q^6 + Q^2)) ≤ K := by
  rw [(clipped_sharp hn).at_radius hq hk]
  have pos : 0 ≤ Q := zero_le_one.trans hq
  have h : Real.sqrt ((Q*Q)^5) = Q^5 := by
    rw [mul_pow,Real.sqrt_mul_self (pow_nonneg pos 5)]
  unfold optimum clipFactor
  have mono : Monotone Real.sqrt := fun _ _ => Real.sqrt_le_sqrt
  rw [mono.map_min, h]
  unfold fullFactor
  rw [← sq Q, ← pow_mul]

theorem simultaneous_full (hn : 5 ≤ n) :
    Simultaneous (id : Target (Fin n)) (optimum fullFactor) :=
  ((full_sharp hn).simultaneous_iff (fun _ => one_le_optimum_full)).mpr feasible_optimum_full

theorem simultaneous_clip (hn : 5 ≤ n) :
    Simultaneous (clip : Target (Fin n)) clipFactor :=
  ((clipped_sharp hn).simultaneous_iff (fun _ => one_le_clipFactor)).mpr feasible_clip

theorem simultaneous_clip_lower (hn : 5 ≤ n) (hg : ∀ r, 1 ≤ r → 1 ≤ g r)
    (h : Simultaneous (clip : Target (Fin n)) g) (hexact : g 1 = 1) (hq : 1 ≤ Q) :
    clipFactor Q ≤ g Q := by
  have h' := ((clipped_sharp hn).simultaneous_iff hg).mp h Q 1 hq le_rfl
  simpa only [hexact,mul_one] using h'

theorem no_simultaneous_optimum_clip (hn : 5 ≤ n) :
    ¬ Simultaneous (clip : Target (Fin n)) (optimum clipFactor) :=
  fun h => not_feasible_optimum_clip
    (((clipped_sharp hn).simultaneous_iff (fun _ => one_le_optimum_clip)).mp h)

theorem full_lipschitz (hn : 5 ≤ n) (hq : 1 ≤ Q) :
    OptimalLip (id : Target (Fin n)) fullFactor Q L ↔ 3 ≤ L := by
  refine ⟨(full_sharp hn).full_lip_lower hq,fun le => ?_⟩
  exact (full_sharp hn).optimal_lip hq (by linarith)
    (one_le_fullFactor (one_le_mul_of_one_le_of_one_le hq hq))
    ((feasible_penalty_full_iff hq).mpr le)

theorem clip_lipschitz (hn : 5 ≤ n) (hq : 1 ≤ Q) :
    OptimalLip (clip : Target (Fin n)) clipFactor Q L ↔ clipExponent Q ≤ L := by
  refine ⟨(clipped_sharp hn).clip_lip_lower hq,fun le => ?_⟩
  have hl : 0 ≤ L := by unfold clipExponent at le; split at le <;> linarith
  exact (clipped_sharp hn).optimal_lip hq hl
    (one_le_clipFactor (one_le_mul_of_one_le_of_one_le hq hq))
    ((feasible_penalty_clip_iff hq).mpr le)

end TripleReports
