import Light.Target

namespace Light
variable {X : Type*} [MetricSpace X] {δ C D r : ℝ}

/-- A finer transverse chain can be used at a smaller lightness constant. -/
theorem Rounds.relax (k : ℕ) (hp : 0 < C) (le : C ≤ D) (hd : 0 < δ)
    {a b : X} {L : ℝ} (h : Rounds δ D r k a b L) : Rounds δ C r k a b L := by
  induction k generalizing a b L with
  | zero => exact h
  | succ k ih =>
    obtain ⟨u,hv,layer⟩ := h
    refine ⟨u,hv,?_⟩
    clear hv
    induction layer with
    | gap l s => exact .gap l s
    | @slit a b x y S L l tr sep children =>
      have step : δ * L / (2*D) ≤ δ * L / (2*C) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      refine .slit (S := S) l ⟨tr.1,?_⟩ sep (fun z hz =>
        ⟨ih (children z hz).1, ih (children z hz).2⟩)
      exact Relation.ReflTransGen.mono (fun _ _ hx => ⟨hx.1.trans step,hx.2⟩) _ _ tr.2
    | append _ _ a b => exact .append a b

/-- Scale data of the successive disks. A single sequence works for all
power inequalities, even when the slit widths tend to zero arbitrarily fast. -/
def DiskRounds (X : Type*) [MetricSpace X] (c : ℝ) : Prop :=
  ∀ m : ℕ, ∃ (N k : ℕ) (ρ : ℝ) (a b : X) (L : ℝ),
    m ≤ N ∧ 0 < k ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ((N:ℝ) / ρ)^N ≤ k ∧
    Rounds (c * ρ) N (1 - 1/(2*(k:ℝ))) k a b L

theorem DiskRounds.deep {c : ℝ} (hc : 0 < c) (h : DiskRounds X c) : DeepCuts X := by
  intro C hC p hp B
  obtain ⟨m,hm⟩ := exists_nat_gt (max (max C p) (max B 1 / c))
  obtain ⟨N,k,ρ,a,b,L,hmN,hk,hρ,one,bound,cuts⟩ := h m
  have lt := hm.trans_le (Nat.cast_le.mpr hmN)
  obtain ⟨⟨u,v⟩,w⟩ := (show (C < (N:ℝ) ∧ p < N) ∧ max B 1 / c < N by
    simpa only [max_lt_iff] using lt)
  have nq := (div_lt_iff₀ hc).mp w
  have hn := hp.trans v.le
  have base : 1 ≤ (N:ℝ)/ρ := (one_le_div hρ).mpr (one.trans hn)
  have big := Real.rpow_le_rpow_of_exponent_le base v.le
  rw [Real.rpow_natCast] at big
  refine ⟨c*ρ,k,a,b,L,by positivity,hk,?_,cuts.relax k hC u.le (by positivity)⟩
  calc
    B < (N:ℝ)*c := (le_max_left B 1).trans_lt nq
    _ ≤ ((N:ℝ)*c)^p := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le ((le_max_right B 1).trans nq.le) hp
    _ = ((N:ℝ)/ρ)^p * (c*ρ)^p := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    _ ≤ (k:ℝ) * (c*ρ)^p := mul_le_mul_of_nonneg_right (big.trans bound) (by positivity)

end Light
