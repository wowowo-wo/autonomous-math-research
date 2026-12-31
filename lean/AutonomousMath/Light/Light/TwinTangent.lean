import Light.TwinModels
import Light.TwinCompact
import Light.TwinFixed

namespace Light.Twin
open Set Metric Filter Charts

variable {Y : Type*} [MetricSpace Y] {z : Y} {L c : ℝ}

/-- The scale sequence is fixed before choosing a model. Even a
subsequence modeled on a single ball in a proper space forces two
different midpoints with one endpoint at its basepoint. -/
theorem pointed_midpoints (hc : 0 < c) (h : Recurs L c z) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (Z : Type*) [MetricSpace Z] [ProperSpace Z] (o : Z),
      (∀ e : ℝ, 0 < e → ∃ᶠ i in atTop, Models z o L (r i) e) →
      ∃ b u v : Z, o ≠ b ∧ c ≤ dist u v ∧
        dist o u = dist o b/2 ∧ dist u b = dist o b/2 ∧
        dist o v = dist o b/2 ∧ dist v b = dist o b/2 := by
  choose a r hr ha up hw using h
  have hz : Tendsto r atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hr i).le) (fun i => (up i).le)
  refine ⟨r,hr,hz,?_⟩
  intro Z _ _ o hZ
  have err : Tendsto (fun n : ℕ => 4*(1/((n:ℝ)+1))) atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 4
  apply compact_midpoints o (L:=L+2) hc err
  intro n
  let e := 1/((n:ℝ)+1)
  have ep : 0 < e := by unfold e;positivity
  have es : e ≤ 1 := div_le_self zero_le_one (by simp)
  obtain ⟨i,hi,g⟩ := ((hZ e ep).and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨K,hk,kl,b,u,v,q⟩ := hw i
  have ei : 1/((i:ℝ)+1) ≤ e := one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr g) _)
  have ne : dist (a i) z < e*r i := by
    have step := mul_le_mul_of_nonneg_right ei (hr i).le
    rw [one_div,inv_mul_eq_div] at step
    exact (ha i).trans_le step
  have qe : Lens K c e (r i) (a i) b u v :=
    ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left ei K) (hr i).le) q.1,q.2⟩
  exact model_midpoints hk kl (hr i) ep es ne qe hi

/-- Even a convergence hypothesis about fixed centers suffices.
It need only supply a subsequence for each sequence of scales. -/
theorem fixed_center_exclusion (M : ℕ → ℕ) {U : Set (Limit M)}
    (ho : IsOpen U) (hne : U.Nonempty) {H : Type*} [NormedAddCommGroup H]
    (cn : CN H) (flat : ∀ x : Y, ∀ r : ℕ → ℝ, (∀ i, 0 < r i) →
      Tendsto r atTop (nhds 0) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      PointedLimit H (fun _ => x) (r ∘ φ)) :
    ¬ ∃ (f : U → Y) (L : NNReal) (C : ℝ), LipschitzWith L f ∧ 0 < C ∧ Controls f C := by
  rintro ⟨f,K,C,hf,hc,h⟩
  let : Nonempty U := hne.to_subtype
  obtain ⟨w,hw⟩ := (dense_centers M ho hf hc h).nonempty
  obtain ⟨r,hr,hz,defect⟩ := fixed_obstruction cn K.coe_nonneg
    (show 0 < (1:ℝ)/2 / (2*C) by positivity) (z:=f w) hw
  obtain ⟨φ,hφ,g⟩ := flat (f w) r hr hz
  exact defect φ hφ g

/-- At a dense set of domain points, a fixed image basepoint is an
endpoint of a segment with two quantitatively separated midpoints in
every proper limit along the selected scales. No existence of limits
in an arbitrary target is asserted. -/
theorem dense_pointed_midpoints (M : ℕ → ℕ) {U : Set (Limit M)} (ho : IsOpen U)
    {f : U → Y} {C : ℝ} {A : NNReal}
    (hf : LipschitzWith A f) (hc : 0 < C) (h : Controls f C) :
    Dense {w : U | ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (Z : Type*) [MetricSpace Z] [ProperSpace Z] (o : Z),
      (∀ e : ℝ, 0 < e → ∃ᶠ i in atTop, Models (f w) o A (r i) e) →
      ∃ b u v : Z, o ≠ b ∧ 1/(4*C) ≤ dist u v ∧
        dist o u = dist o b/2 ∧ dist u b = dist o b/2 ∧
        dist o v = dist o b/2 ∧ dist v b = dist o b/2} := by
  refine (dense_centers M ho hf hc h).mono ?_
  intro w hw
  have hr : Recurs A (1/2 / (2*C)) (f w) := hw
  rw [show (1:ℝ)/2 / (2*C) = 1/(4*C) by field_simp; ring] at hr
  exact pointed_midpoints (by positivity) hr

end Light.Twin
