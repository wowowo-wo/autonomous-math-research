import Exactness.Oscillation

namespace Exactness
open Classical Finset
variable {X I : Type} [MetricSpace X]

def Controlled (q : X → Row I) (S : ℝ) :=
  ∀ i x y, (q x).weight i ≠ 0 → (q y).weight i ≠ 0 → dist x y ≤ S

def Slow (q : X → Row I) (η : ℝ) :=
  ∀ x y, ∑' i, |(q x).weight i - (q y).weight i| ≤ η * dist x y + η

def Balls (q : X → Row I) (η : ℝ) :=
  ∀ x, ∃ i, ∀ y, dist x y ≤ 1/η → (q y).weight i ≠ 0

def CDV (X : Type) [MetricSpace X] (simplicial balls : Bool) :=
  ∀ η : ℝ, 0 < η → ∃ (I : Type) (q : X → Row I) (S : ℝ),
    0 ≤ S ∧ Controlled q S ∧ Slow q η ∧
    (simplicial = true → ∀ x, (q x).Finite) ∧ (balls = true → Balls q η)

theorem Slow.near {q : X → Row I} {R ε : ℝ} (hr : 0 < R) (he : 0 < ε)
    (b : Slow q (ε/(R+1))) (x y : X) (hxy : dist x y ≤ R) : Close (q x) (q y) ε := by
  apply Close.of_l1
  have pos : 0 < R+1 := by linarith
  have e := mul_le_mul_of_nonneg_left hxy (div_nonneg he.le pos.le)
  linarith [b x y,div_mul_cancel₀ ε pos.ne']

theorem CDV.exact {s b : Bool} (h : CDV X s b) : Exact X := by
  apply (exact_iff_partitions X).mpr
  intro R ε hr he
  obtain ⟨I,p,S,hs,sp,bp,_⟩ := h (ε/(R+1)) (by exact div_pos he (by linarith))
  exact ⟨I,p,S,hs,sp,bp.near hr he⟩

theorem Osc.upgrade {q : X → Row I} {η : ℝ} (hη : 0 < η)
    (fq : ∀ x, (q x).Finite) (ho : Osc q (2/η) (min (η/2) (1/2))) :
    Slow q η ∧ Balls q η := by
  have hr : 0 ≤ 2/η := div_nonneg (by norm_num) hη.le
  constructor
  · intro x y
    by_cases h : dist x y ≤ 2/η
    · exact ((ho.near hr x y h).l1).trans (by
        linarith [min_le_left (η/2) (1/2:ℝ),mul_nonneg hη.le (dist_nonneg (x:=x) (y:=y))])
    have h' : Close (q x) (q y) 1 := by
      intro J
      rw [← Row.finite_mass,← Row.finite_mass]
      linarith [(q x).charge.le_one J,(q y).charge.pos J]
    exact h'.l1.trans (by nlinarith [(div_lt_iff₀ hη).mp (lt_of_not_ge h)])
  intro x
  obtain ⟨i,hi⟩ := ho.cover (by linarith [min_le_right (η/2) (1/2:ℝ)]) hr fq x
  exact ⟨i,fun y hy => hi y (hy.trans (div_le_div_of_nonneg_right (by norm_num) hη.le))⟩

theorem exact_iff_CDV (X : Type) [MetricSpace X] (s b : Bool) : Exact X ↔ CDV X s b := by
  refine ⟨?_,CDV.exact⟩
  intro h η he
  obtain ⟨L,q,hl,fq,sq,ho⟩ := h.oscillation (2/η) (min (η/2) (1/2)) (div_pos (by norm_num) he)
    (lt_min (by linarith) (by norm_num))
  obtain ⟨l,r⟩ := ho.upgrade he fq
  refine ⟨X,q,2*L,by linarith,?_,l,fun _ => fq,fun _ => r⟩
  intro i x y hx hy
  linarith [dist_triangle x i y,dist_comm y i,le_of_not_gt (mt (sq x i) hx),
    le_of_not_gt (mt (sq y i) hy)]

end Exactness
