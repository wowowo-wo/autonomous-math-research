import Light.TwinOpen

namespace Light.Twin

open Charts Filter Metric

variable {Y H : Type*} [MetricSpace Y] [NormedAddCommGroup H]

/-- Only pair distortion on the four witnesses is used. The approximating
map may be based somewhere other than either endpoint of the lens. -/
theorem exclude_lens_near {K c δ r : ℝ} {a b u v z : Y} {L : ℝ}
    (h : Lens K c δ r a b u v) (hk : 0 ≤ K) (kl : K ≤ L) (hc : 0 < c)
    (he : δ ≤ c/4) (ep : 0 < δ) (small : 128*(K+1)*δ ≤ c^2)
    (hr : 0 < r) (near : dist a z ≤ r) {F : Y → H}
    (good : BallApprox z r (L+1) δ F) (cn : CN H) : False := by
  obtain ⟨lb,ab,uv,au,ub,av,vb⟩ := h
  have lr := mul_le_mul_of_nonneg_right kl hr.le
  have kr := mul_nonneg hk hr.le
  have inside (y : Y) (hy : dist a y ≤ K*r) : y ∈ closedBall z ((L+1)*r) := by
    apply mem_closedBall.mpr
    linarith only [hy,near,lr,dist_triangle_left y z a]
  have ha := inside a (by rw [dist_self];exact kr)
  have hb := inside b ab
  have hu := inside u (by linarith only [au,kr])
  have hv := inside v (by linarith only [av,kr])
  have bound (x y : Y) (hx : x ∈ closedBall z ((L+1)*r))
      (hy : y ∈ closedBall z ((L+1)*r)) (hxy : dist x y ≤ K*r/2) :
      |dist (F x) (F y)| ≤ K/2+δ := by
    rw [abs_of_nonneg dist_nonneg]
    have hq : dist x y / r ≤ K/2 := (div_le_iff₀ hr).mpr (by linarith)
    linarith [(abs_lt.mp (good.2.1 x hx y hy)).2]
  have front : K-2*δ ≤ dist (F a) (F b) := by
    linarith [(abs_lt.mp (good.2.1 a ha b hb)).1, (lt_div_iff₀ hr).mpr lb]
  obtain ⟨m,_,_,g⟩ := cn (F a) (F b)
  have step := squeeze_mid K c δ _ _ _ _ hk hc he ep small front
    (bound a u ha hu au) (bound u b hu hb ub) (g (F u))
  have next := squeeze_mid K c δ _ _ _ _ hk hc he ep small front
    (bound a v ha hv av) (bound v b hv hb vb) (g (F v))
  linarith [(abs_lt.mp (good.2.1 u hu v hv)).1,(lt_div_iff₀ hr).mpr uv,
    dist_triangle_right (F u) (F v) m]

/-- Lenses based at o(r) distance from one fixed center exclude even a
subsequence converging at that center to the given midpoint model. -/
theorem fixed_obstruction (cn : CN H) {z : Y} {L c : ℝ} (hl : 0 ≤ L) (hc : 0 < c)
    (bad : ∀ n : ℕ, ∃ a : Y, ∃ r : ℝ, 0 < r ∧ dist a z < r/((n:ℝ)+1) ∧
      r < 1/((n:ℝ)+1) ∧ ∃ K : ℝ, 0 ≤ K ∧ K ≤ L ∧ ∃ b u v : Y,
        Lens K c (1/((n:ℝ)+1)) r a b u v) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬ PointedLimit H (fun _ => z) (r ∘ φ) := by
  choose a r hr close upper lens using bad
  have hz : Tendsto r atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hr i).le) (fun i => (upper i).le)
  refine ⟨r,hr,hz,?_⟩
  intro φ mono flat
  let δ := min (c/4) (c^2 / (128*(L+1)))
  have ep : 0 < δ := by unfold δ; positivity
  have small : 128*(L+1)*δ ≤ c^2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have low : Tendsto (fun n => 1 / ((φ n:ℝ)+1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  obtain ⟨i,⟨F,good⟩,hi⟩ := ((flat (L+1) (by linarith) δ ep).and
    (low.eventually_lt_const ep)).exists
  obtain ⟨K,hk,kl,b,u,v,h⟩ := lens (φ i)
  have near := (close (φ i)).le.trans (div_le_self (hr (φ i)).le (by simp))
  have s : 128*(K+1)*δ ≤ c^2 :=
    (mul_le_mul_of_nonneg_right (by linarith : 128*(K+1) ≤ 128*(L+1)) ep.le).trans small
  have h' : Lens K c δ (r (φ i)) (a (φ i)) b u v :=
    ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left hi.le K) (hr _).le) h.1,h.2⟩
  exact exclude_lens_near h' hk kl hc (min_le_left _ _) ep s (hr _) near good cn

end Light.Twin
