import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.MetricSpace.Lipschitz

namespace Light

variable {X : Type*} [MetricSpace X]

/-- Segment interpolation, required at each distance separately. -/
def Interpolates (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ u : ℝ, 0 ≤ u → u ≤ dist x y →
    ∃ z : X, dist x z = u ∧ dist z y = dist x y - u

def Chain (S : Set X) (r : ℝ) (p q : X) : Prop :=
  p ∈ S ∧ Relation.ReflTransGen (fun x y => dist x y ≤ r ∧ y ∈ S) p q

theorem Chain.cross {S : Set X} {r u : ℝ} {p q : X} (h : Chain S r p q)
    (hr : 0 < r) (hu : 0 ≤ u) (hq : u ≤ dist p q) :
    ∃ x ∈ S, u ≤ dist p x ∧ dist p x ≤ u + r := by
  obtain ⟨hp, h⟩ := h
  induction h with
  | refl =>
    rw [dist_self] at hq
    exact ⟨p, hp, by simpa using hq, by rw [dist_self]; linarith⟩
  | @tail a b _ hab ih =>
    by_cases ha : u ≤ dist p a
    · exact ih ha
    exact ⟨b, hab.2, hq, by linarith [dist_triangle p a b, hab.1]⟩

def Controls {Y : Type*} [MetricSpace Y] (f : X → Y) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ E : Set Y, (∀ x ∈ E, ∀ y ∈ E, dist x y ≤ r) →
    ∀ p q : X, Chain (f ⁻¹' E) r p q → dist p q ≤ C * r

def UniformRadial (X : Type*) [MetricSpace X] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ o : X, LipschitzWith 1 (dist o) ∧ Controls (dist o) C

end Light
