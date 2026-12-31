import Light.EndpointSeq
namespace Light.Sharp.Limit
open Filter Topology Set

noncomputable def base (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Stream where
  get m := ⟨(t*2^m,1),base_mem m 0 _ ⟨by
    have hh := ht.1
    rw [zero_sub]
    exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity),
    by simpa using mul_le_mul_of_nonneg_right ht.2 (show (0:ℝ) ≤ 2^m by positivity)⟩⟩

theorem base_dist (t u : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    dist (base t ht : X) (base u hu : X) = dist t u := by
  apply tendsto_nhds_unique (td _ _)
  have he : d (base t ht) (base u hu) = fun _ => dist t u := by
    funext m
    unfold d
    rw [div_eq_iff (by positivity)]
    have h : dist (t*2^m) (u*2^m) = dist t u * 2^m := by
      rw [Real.dist_eq,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^m)]
    rw [← h]
    have hb (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : v*2^m ∈ Icc (0-2^m) (0+2^m) := by
      rw [zero_sub,zero_add]
      exact ⟨le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hv.1 (by positivity)),
        by simpa using mul_le_mul_of_nonneg_right hv.2 (show (0:ℝ) ≤ 2^m by positivity)⟩
    apply le_antisymm
    · apply cost_le (u := (base t ht).get m) (v := (base u hu).get m)
      exact .line lip_flat (by rintro _ ⟨x,hx,rfl⟩;exact base_mem _ _ _ hx) (hb _ ht) (hb _ hu)
    · apply le_trans _ (cost_lb (tree_linked m 0) ((base t ht).get m) ((base u hu).get m))
      rw [Prod.dist_eq]
      exact le_max_left _ _
  rw [he]
  exact tendsto_const_nhds

theorem base_radial (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    dist origin (base t ht : X) = 1 := by
  have hz : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) L (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).inv_tendsto_atTop.mono_left
      (Ultrafilter.of_le atTop)
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto (td ⟨root⟩ _) tendsto_const_nhds
    exact Eventually.of_forall fun m => (div_le_iff₀ (by positivity : (0:ℝ)<2^m)).mpr
      (by rw [one_mul]; exact root_dist _)
  · have ht' := (tendsto_const_nhds (x := (1:ℝ))).sub hz
    rw [sub_zero] at ht'
    apply le_of_tendsto_of_tendsto ht' (td ⟨root⟩ (base t ht))
    apply Eventually.of_forall
    intro m
    have h := cost_lb (tree_linked m 0) (root m) ((base t ht).get m)
    rw [Prod.dist_eq] at h
    have h' : dist ((2:ℝ)^m) 1 ≤ dist (root m) ((base t ht).get m) := (le_max_right _ _).trans h
    rw [Real.dist_eq] at h'
    unfold d
    rw [le_div_iff₀ (by positivity)]
    dsimp only
    rw [sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
    exact (le_abs_self _).trans h'

/-- The endpoint model contains an isometric unit interval in the unit sphere. -/
theorem endpoint_obstruction (C : ℝ) : ¬ Controls (dist origin) C := by
  intro hc
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 C)
  have hp : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hh : C < (n:ℝ) := (le_max_right _ _).trans_lt hn
  have ht (i : ℕ) (h : i ≤ n) : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast h)⟩
  let b (i : ℕ) (h : i ≤ n) : X := base ((i:ℝ)/n) (ht i h)
  have ch (i : ℕ) (h : i ≤ n) :
      Chain (dist origin ⁻¹' {(1:ℝ)}) (1/n) (b 0 (Nat.zero_le n)) (b i h) := by
    refine ⟨base_radial _ _,?_⟩
    induction i with
    | zero => exact .refl
    | succ i ih =>
      refine (ih (Nat.le_of_succ_le h)).tail ⟨?_,base_radial _ _⟩
      dsimp only [b]
      rw [base_dist,dist_comm,Real.dist_eq,← sub_div,Nat.cast_succ,add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
  have hd := hc (1/n) (by positivity) _ (by simp) _ _ (ch n le_rfl)
  dsimp only [b] at hd
  rw [base_dist,Nat.cast_zero,zero_div,div_self hp.ne',Real.dist_eq,
    ← mul_div_assoc,mul_one,le_div_iff₀ hp] at hd
  norm_num at hd
  exact hh.not_ge hd

end Light.Sharp.Limit
