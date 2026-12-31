import Light.TwinOpen

namespace Light.Twin

private theorem span_bound {Z : Type*} [MetricSpace Z] {v : Set.Icc (0:ℝ) 1 → Z} {C r : ℝ}
    (h : Controls v C) (hr : 0 < r) (small : ∀ s t, dist (v s) (v t) ≤ r) :
    1 ≤ C*r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  have hnr := (div_lt_iff₀ hr).mp hn
  have hp : (0:ℝ) < n := by exact lt_trans (by positivity) hn
  let b (i : ℕ) (hi : i ≤ n) : Set.Icc (0:ℝ) 1 :=
    ⟨i/(n:ℝ), by positivity, (div_le_one hp).mpr (by exact_mod_cast hi)⟩
  have ch (i : ℕ) (hi : i ≤ n) :
      Chain (v ⁻¹' Set.range v) r (b 0 (Nat.zero_le n)) (b i hi) := by
    refine ⟨Set.mem_range_self _,?_⟩
    induction i with
    | zero => exact .refl
    | succ i ih =>
      refine (ih (by omega)).tail ⟨?_,Set.mem_range_self _⟩
      change dist ((i:ℝ)/n) (((i+1:ℕ):ℝ)/n) ≤ _
      rw [dist_comm,Real.dist_eq,← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
        abs_of_pos (by positivity)]
      exact (div_le_iff₀ hp).mpr (by linarith)
  have bound := h _ (by positivity) _ (by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    exact small s t) _ _ (ch n le_rfl)
  change dist ((0:ℕ)/(n:ℝ)) ((n:ℝ)/n) ≤ C*r at bound
  rw [Nat.cast_zero,zero_div,div_self hp.ne',Real.dist_eq] at bound
  norm_num at bound
  exact bound

theorem curve_diameter {Z : Type*} [MetricSpace Z] {v : Set.Icc (0:ℝ) 1 → Z} {C : ℝ}
    (hc : 0 < C) (h : Controls v C) : ∃ s t, 1/(2*C) < dist (v s) (v t) := by
  by_contra! small
  have bound := span_bound h (by positivity : 0 < 1/(2*C)) small
  rw [show C*(1/(2*C)) = 1/2 by field_simp] at bound
  norm_num at bound

theorem span_attained {Z : Type*} [MetricSpace Z] {v : Set.Icc (0:ℝ) 1 → Z} {C : ℝ}
    (hc : 0 < C) (h : Controls v C) (hv : Continuous v) :
    ∃ s t, 1/C ≤ dist (v s) (v t) := by
  let I := Set.Icc (0:ℝ) 1
  let D : I × I → ℝ := fun p => dist (v p.1) (v p.2)
  have cont : Continuous D := (hv.comp continuous_fst).dist (hv.comp continuous_snd)
  obtain ⟨⟨s,t⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.continuousOn
  have maxD (a b : I) : dist (v a) (v b) ≤ dist (v s) (v t) :=
    hm (Set.mem_univ (a,b))
  obtain ⟨a,b,hab⟩ := curve_diameter hc h
  have pos := lt_of_lt_of_le (lt_trans (by positivity) hab) (maxD a b)
  refine ⟨s,t,(div_le_iff₀ hc).mpr ?_⟩
  rw [mul_comm]
  exact span_bound h pos maxD

end Light.Twin
