import Light.FlatEnergy

namespace Light
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The cut data needed in an arbitrarily small neighborhood. The number of
rounds may grow with the inverse transverse separation, and the choice of
marks can get finer independently of that separation. -/
def DeepCuts (X : Type*) [MetricSpace X] : Prop :=
  ∀ C : ℝ, 0 < C → ∀ p : ℝ, 1 ≤ p → ∀ B : ℝ,
    ∃ (δ : ℝ) (k : ℕ) (a b : X) (L : ℝ), 0 < δ ∧ 0 < k ∧
      B < k * δ ^ p ∧ Rounds δ C (1 - 1/(2*(k:ℝ))) k a b L

theorem DeepCuts.obstruction {κ p : ℝ} (h : DeepCuts X)
    (hp : 1 ≤ p) (hk : 0 < κ) (mid : MidpointPower Y p κ) :
    ¬ ∃ (f : X → Y) (K : NNReal) (C : ℝ), LipschitzWith K f ∧ 0 < C ∧ Controls f C := by
  rintro ⟨f,K,C,lip,c,light⟩
  obtain ⟨δ,k,a,b,L,d,pos,depth,layer⟩ :=
    h C c p hp (2 * (K:ℝ)^p * (2*C)^p / κ)
  obtain ⟨lo,hi,half⟩ := retained_fraction k pos
  obtain ⟨w,hw,ref⟩ := Rounds.budget lo hi k layer
  have l := ref.positive
  have nn : 0 ≤ energy p L (f a) (f b) := by unfold energy; positivity
  have bound := ref.power_bound hp hk mid c d lip light
  have depth' : 2 * (K:ℝ)^p < k * (κ * (δ / (2*C)) ^ p) := by
    rw [Real.div_rpow d.le (by positivity), ← mul_div_assoc, ← mul_div_assoc,
      lt_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ hk] at depth
    linarith
  have use : (k:ℝ)*(1/2)*L ≤ w :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left half (by positivity)) l.le).trans hw
  have comp := mul_le_mul_of_nonneg_right use (show 0 ≤ κ * (δ / (2*C)) ^ p by positivity)
  linarith [mul_lt_mul_of_pos_left depth' l]

/-- A local conclusion using the restricted ambient metric, with no normalization
of the Lipschitz factor of the proposed map. -/
theorem neighborhood_obstruction {κ p : ℝ} {o : X}
    (h : ∀ r : ℝ, 0 < r → DeepCuts (Metric.ball o r))
    (hp : 1 ≤ p) (hk : 0 < κ) (mid : MidpointPower Y p κ)
    (S : Set X) (ho : S ∈ nhds o) :
    ¬ ∃ (f : S → Y) (K : NNReal) (C : ℝ), LipschitzWith K f ∧ 0 < C ∧ Controls f C := by
  rintro ⟨f,K,C,lip,c,light⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ho
  let ι := Set.inclusion sub
  have iso : Isometry ι := fun _ _ => rfl
  apply (h r hr).obstruction hp hk mid
  refine ⟨f ∘ ι,K,C,by simpa using lip.comp iso.lipschitzWith,c,?_⟩
  intro t ht E hE x y chain
  apply light t ht E hE (ι x) (ι y)
  refine ⟨chain.1,?_⟩
  exact chain.2.lift ι (fun _ _ h => ⟨h.1,h.2⟩)

end Light
