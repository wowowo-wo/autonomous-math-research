import Light.ScaleCuts

namespace Light

variable {W X Y Z : Type*} [MetricSpace W] [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Allow changes of both the ambient length metric and the target norm. -/
theorem Controls.transfer {i : W → X} {f : X → Y} {e : Y → Z}
    {A B D : NNReal} {C : ℝ} (hi : LipschitzWith A i) (hb : AntilipschitzWith B i)
    (he : AntilipschitzWith D e) (h : Controls f C) :
    Controls (e ∘ f ∘ i) (((B:ℝ)+1) * (C * ((A:ℝ)+D+1))) := by
  intro r hr S diam x y chain
  let R := ((A:ℝ)+D+1)*r
  have pos : 0 < R := by dsimp [R]; positivity
  have width : ∀ a ∈ e ⁻¹' S, ∀ b ∈ e ⁻¹' S, dist a b ≤ R := by
    intro a ha b hb'
    exact (he.le_mul_dist a b).trans
      (mul_le_mul (by linarith [A.coe_nonneg] : (D:ℝ) ≤ A + (D:ℝ) + 1)
        (diam _ ha _ hb') dist_nonneg (by positivity))
  have path : Chain (f ⁻¹' (e ⁻¹' S)) R (i x) (i y) := by
    refine ⟨chain.1, chain.2.lift i ?_⟩
    intro a b hab
    exact ⟨(hi.dist_le_mul a b).trans
      (mul_le_mul (by linarith [D.coe_nonneg] : (A:ℝ) ≤ A + (D:ℝ) + 1)
        hab.1 dist_nonneg (by positivity)), hab.2⟩
  have endpt := h R pos _ width _ _ path
  refine (hb.le_mul_dist x y).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul (by linarith : (B:ℝ) ≤ B + (1:ℝ)) endpt dist_nonneg (by positivity)

/-- Use the disks in the original metric, then map the ambient space into
the smoothed metric. The target may be given a different equivalent norm. -/
theorem disk_neighborhood {o : W} {c p κ : ℝ} {i : W → X} {e : Y → Z}
    {A B D E : NNReal} (hc : 0 < c)
    (disks : ∀ r : ℝ, 0 < r → DiskRounds (Metric.ball o r) c)
    (hi : LipschitzWith A i) (hb : AntilipschitzWith B i)
    (he : LipschitzWith E e) (hd : AntilipschitzWith D e)
    (hp : 1 ≤ p) (hk : 0 < κ) (mid : MidpointPower Z p κ)
    (S : Set X) (hs : S ∈ nhds (i o)) :
    ¬ ∃ (f : S → Y) (K : NNReal) (C : ℝ), LipschitzWith K f ∧ 0 < C ∧ Controls f C := by
  rintro ⟨f,K,C,lip,pos,controls⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hi.continuous.continuousAt.preimage_mem_nhds hs)
  let j : Metric.ball o r → S := fun a => ⟨i a,sub a.prop⟩
  have hl : LipschitzWith A j := LipschitzWith.of_dist_le_mul fun a b => hi.dist_le_mul a b
  have ha : AntilipschitzWith B j := AntilipschitzWith.of_le_mul_dist fun a b => hb.le_mul_dist a b
  apply ((disks r hr).deep hc).obstruction hp hk mid
  refine ⟨e ∘ f ∘ j,E*(K*A),_,he.comp (lip.comp hl),?_,controls.transfer hl ha hd⟩
  positivity

end Light
