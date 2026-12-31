import Light.Fan

namespace Light

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A record of subdivisions and transverse chains between successive tips.
The last parameter is a lower bound on length counted with multiplicity
for every choice of a mark at each replacement. -/
inductive Refined (δ C : ℝ) : X → X → ℝ → ℝ → Prop where
  | edge {a b : X} {L : ℝ} (l : 0 < L) (retained : dist a b ≤ L) : Refined δ C a b L 0
  | join {a z b : X} {A B u v : ℝ}
      (left : Refined δ C a z A u) (right : Refined δ C z b B v) :
      Refined δ C a b (A+B) (u+v)
  | cut {a b x y : X} {S : Set X} {L w : ℝ} (u v : X → ℝ) (l : 0 < L)
      (transverse : Chain S (δ * L / (2*C)) x y) (sep : δ * L ≤ dist x y)
      (left : ∀ z ∈ S, Refined δ C a z (L/2) (u z))
      (right : ∀ z ∈ S, Refined δ C z b (L/2) (v z))
      (cost : ∀ z ∈ S, w ≤ L + u z + v z) : Refined δ C a b L w

variable {a b : X} {L w p κ δ C : ℝ} {f : X → Y}

theorem Refined.positive (h : Refined δ C a b L w) : 0 < L := by
  induction h with
  | edge l _ => exact l
  | join _ _ ih jh => exact add_pos ih jh
  | cut _ _ l _ _ _ _ _ _ _ => exact l

theorem Refined.power_bound {K : NNReal} (hp : 1 ≤ p) (hk : 0 < κ) (mid : MidpointPower Y p κ)
    (c : 0 < C) (d : 0 < δ) (lip : LipschitzWith K f) (light : Controls f C)
    (h : Refined δ C a b L w) :
    energy p L (f a) (f b) + w * (κ * (δ / (2*C)) ^ p) ≤ L * (K:ℝ)^p := by
  induction h with
  | @edge a b L l h =>
    have ll : dist (f a) (f b) ≤ (K:ℝ) * L :=
      (lip.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left h (by positivity))
    have hs := Real.rpow_le_rpow (div_nonneg dist_nonneg l.le)
      ((div_le_iff₀ l).mpr ll) (show 0 ≤ p by linarith)
    simpa only [energy, zero_mul, add_zero] using mul_le_mul_of_nonneg_left hs l.le
  | @join a z b A B u v left right ih jh =>
    have h := energy_join hp left.positive right.positive (f a) (f z) (f b)
    rw [add_mul]
    linarith
  | @cut a b x y S L w u v l tr sep _ _ cost ih jh =>
    obtain ⟨z,sz,hz⟩ := fan_gain hp hk mid c d l light tr sep a b
    have hs := mul_le_mul_of_nonneg_right (cost z sz)
      (show 0 ≤ κ * (δ / (2*C)) ^ p by positivity)
    rw [add_mul,add_mul] at hs
    linarith [ih z sz,jh z sz]

theorem Refined.bound (hp : 1 ≤ p) (hk : 0 < κ) (mid : MidpointPower Y p κ)
    (c : 0 < C) (d : 0 < δ) (lip : LipschitzWith 1 f) (light : Controls f C)
    (h : Refined δ C a b L w) :
    energy p L (f a) (f b) + w * (κ * (δ / (2*C)) ^ p) ≤ L := by
  simpa using h.power_bound hp hk mid c d lip light

theorem Refined.obstruction (hp : 1 ≤ p) (hk : 0 < κ) (mid : MidpointPower Y p κ)
    (c : 0 < C) (d : 0 < δ) (h : Refined δ C a b L w)
    (large : L < w * (κ * (δ / (2*C)) ^ p)) :
    ¬ ∃ f : X → Y, LipschitzWith 1 f ∧ Controls f C := by
  rintro ⟨f,lip,light⟩
  have hh := h.bound hp hk mid c d lip light
  have nn : 0 ≤ energy p L (f a) (f b) := by
    have := h.positive
    unfold energy
    positivity
  linarith

end Light
