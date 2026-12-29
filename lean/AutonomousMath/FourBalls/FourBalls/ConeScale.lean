import FourBalls.Cone

/-! # Choosing basepoints for an arbitrary scaling sequence -/

namespace FourBalls
noncomputable section
open Filter
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X]

namespace Frame

/-- At indices before the first useful grid, a constant map on a small
cube satisfies the estimates. No change to the prescribed scale is needed. -/
private theorem small_frame (o : X) {L : ℝ} (pos : 0 < L) :
    ∃ g : Frame X (min L 1), g.scale = L := by
  have pm := lt_min pos zero_lt_one
  have sm : min L 1 ≤ 1 := min_le_right _ _
  refine ⟨⟨L,min_le_left _ _,fun _ _ _ => o,o,o,o,o,0,?_,?_,?_⟩,rfl⟩
  · intro p
    refine le_trans (neg_nonpos.mpr (div_nonneg zero_le_one pm.le))
      (div_nonneg ?_ pos.le)
    unfold sumDist
    linarith [dist_nonneg (x := p) (y := o)]
  · intro x y z hx hy hz
    have large : 4 ≤ 4 / min L 1 := (le_div_iff₀ pm).mpr (by linarith)
    rw [abs_le] at hx hy hz
    simp only [dist_self,sub_zero,zero_div,zero_sub,abs_neg,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro x y z u v w hx hy hz hu hv hw
    have large : 7 ≤ 7 / min L 1 := (le_div_iff₀ pm).mpr (by linarith)
    rw [dist_self,zero_div,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    linarith [abs_sub x u, abs_sub y v, abs_sub z w]

private def thresholdScale (h : ℝ) (k : ℕ) : ℝ :=
  (200*((2*k^2 : ℕ) : ℝ)^2*h + 1) * k

/-- Choose cube radii diverging slowly enough that the grid errors
remain within one mesh interval at the specified scales. -/
theorem prescribed (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤)
    (L : ℕ → ℝ) (pos : ∀ n, 0 < L n) (grows : Tendsto L atTop atTop) :
    ∃ R : ℕ → ℝ, (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧
      ∀ n, ∃ g : Frame X (R n), g.scale = L n := by
  let h := (D₃ X).toReal + 1
  let N (n : ℕ) := Nat.findGreatest (fun k => thresholdScale h k ≤ L n) n
  have big : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 (fun k => ?_)
    filter_upwards [eventually_ge_atTop k, grows.eventually
      (eventually_ge_atTop (thresholdScale h k))] with n hnk hl
    exact Nat.le_findGreatest hnk hl
  let R (n : ℕ) : ℝ := if 0 < N n then N n else min (L n) 1
  refine ⟨R,?_,?_,?_⟩
  · intro n
    unfold R
    split
    · exact Nat.cast_pos.mpr ‹_›
    · exact lt_min (pos n) zero_lt_one
  · apply (tendsto_natCast_atTop_atTop.comp big).congr'
    filter_upwards [big.eventually (eventually_gt_atTop 0)] with n hn
    exact (ite_eq_left hn : R n = _).symm
  intro n
  unfold R
  by_cases hn : 0 < N n
  · rw [ite_eq_left hn]
    have pn : (0:ℝ) < N n := Nat.cast_pos.mpr hn
    have room : thresholdScale h (N n) ≤ L n :=
      Nat.findGreatest_spec (P := fun k => thresholdScale h k ≤ L n)
        (Nat.zero_le n) (by simpa [thresholdScale] using (pos n).le)
    obtain ⟨g,hg⟩ := frame_of_step (l := L n / N n) (h := h) fin inf (N n) hn
      (lt_add_one _) ((le_div_iff₀ pn).mpr room)
    exact ⟨g,hg.trans (mul_div_cancel₀ _ pn.ne')⟩
  · rw [ite_eq_right hn]
    obtain ⟨g⟩ := exists_frame fin inf 1 zero_lt_one
    exact small_frame g.a (pos n)

end Frame

/-- The scale sequence may be prescribed in advance. One sequence of
basepoints then suffices for every free ultrafilter on the natural numbers. -/
theorem prescribed_scale (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤)
    (L : ℕ → ℝ) (pos : ∀ n, 0 < L n) (grows : Tendsto L atTop atTop) :
    ∃ b : ℕ → X, ∀ ω : Ultrafilter ℕ, ∀ free : (ω : Filter ℕ) ≤ atTop,
      Nonempty (Flat (AsymptoticCone ⟨b,L,pos,grows,ω,free⟩)) := by
  obtain ⟨R,pr,gr,frames⟩ := Frame.prescribed fin inf L pos grows
  let g := fun n => (frames n).choose
  have geq : (fun n => (g n).scale) = L := funext fun n => (frames n).choose_spec
  refine ⟨fun n => (g n).f 0 0 0,?_⟩
  intro ω free
  obtain ⟨D,hu,hs,hb,⟨A⟩⟩ := Frame.integrate g pr gr free
  have deq : D = ⟨fun n => (g n).f 0 0 0,L,pos,grows,ω,free⟩ := by
    cases D
    simp only at hu hs hb
    rw [geq] at hs
    subst_vars
    rfl
  rw [← deq]
  exact ⟨A.quotient⟩

end
end FourBalls
