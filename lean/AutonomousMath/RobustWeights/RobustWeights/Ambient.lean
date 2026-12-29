import RobustWeights.Weights
import RobustWeights.Duplicate

/-! # Matched samples in an ambient space and exact replicas -/


namespace RobustWeights
noncomputable section
open Finset Equiv

variable {X Y Z : Type*} [Fintype X] [Fintype Y] {d : X → X → ℝ} {e : Y → Y → ℝ}
  {ρ : Z → Z → ℝ} {a h : ℝ}

def induce (ρ : Z → Z → ℝ) (f : X → Z) (x y : X) := ρ (f x) (f y)

omit [Fintype X] in
theorem Metric.induced (m : Metric ρ) (f : X → Z) : Metric (induce ρ f) :=
  ⟨fun _ _ => m.nn _ _,fun _ => m.diag _,fun _ _ => m.symm _ _,fun _ _ _ => m.tri _ _ _⟩

theorem matching (m : Metric ρ) (ha : 0 < a) (u : X → Z) (v : Y → Z) (f : X ≃ Y)
    (near : ∀ i, ρ (u i) (v (f i)) ≤ h) (x : X) :
    |weight (induce ρ u) a x - weight (induce ρ v) a (f x)| ≤ 4*h/a := by
  rw [show 4*h = 2*(2*h) by linarith]
  refine change (m.induced u) (m.induced v) ha f ?_ x
  intro i j
  unfold induce
  rw [abs_le]
  constructor
  · linarith [m.tri (v (f i)) (u i) (v (f j)),m.tri (u i) (u j) (v (f j)),
      m.symm (v (f i)) (u i),near i,near j]
  · linarith [m.tri (u i) (v (f i)) (u j),m.tri (v (f i)) (v (f j)) (u j),
      m.symm (v (f j)) (u j),near i,near j]

theorem replicas (m : Metric d) (p : Metric e) (ha : 0 < a)
    (r : X → Y) (onto : Function.Surjective r)
    (dist : ∀ i j, d i j = e (r i) (r j)) (x : X)
    (inj : ∀ z z', e (r x) (r z) < a → r z = r z' → z = z') :
    weight d a x = weight e a (r x) := by
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨r x⟩
  rw [formula m ha,formula p ha]
  exact duplicate m p onto dist (plan m ha).win (plan p ha).win
    (plan m ha).stop (plan p ha).stop x inj

end
end RobustWeights
