import Mathlib.Topology.MetricSpace.Isometry
import Bic.Prescribe

/-! # Consistency-preserving extension along a tight embedding -/
open Set
namespace Bic
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Distances to the embedded copy cannot be simultaneously shortened with a strict improvement.
This is the extremality property of the points in the injective hull. -/
def Tight (i : X → Y) : Prop :=
  ∀ z w : Y, (∀ x : X, dist w (i x) ≤ dist z (i x)) → w = z

theorem straight_lift {i : X → Y} (h : Hyper Y) (he : Isometry i) (ht : Tight i)
    {p : ℝ → X} (hp : ∀ x : X, Joint p (fun _ => x)) (z : Y) :
    Joint (i ∘ p) (fun _ => z) := by
  intro a ha b hb u hu v hv t h₁
  let B := Set.range fun x : X => (i x, dist z (i x))
  have hB : PairwiseBalls B := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact through (le_refl (dist z (i x))) (le_refl (dist z (i y)))
  let r := mix (dist (i (p a)) z) (dist (i (p b)) z) t
  have hr : 0 ≤ r := by
    simpa [r] using mix_mono h₁ (dist_nonneg (x:=i (p a)) (y:=z))
      (dist_nonneg (x:=i (p b)) (y:=z))
  have hc : ∀ e ∈ B, dist (i (p (mix a b t))) e.1 ≤ r + e.2 := by
    rintro _ ⟨x,rfl⟩
    simp only [he.dist_eq]
    apply (hp x _ ha _ hb _ hu _ hv _ h₁).trans
    have hh (s : ℝ) : dist (p s) x ≤ dist (i (p s)) z + dist z (i x) := by
      rw [← he.dist_eq]
      exact dist_triangle _ _ _
    apply (mix_mono h₁ (hh a) (hh b)).trans
    exact le_of_eq (by unfold r mix; ring)
  obtain ⟨w, hw, hle⟩ := balls_hit h hB hr hc
  have hwz := ht z w (fun x => hw _ ⟨x,rfl⟩)
  rw [hwz,dist_comm] at hle
  exact hle

theorem joint_const {σ : X → X → ℝ → X} {C : Set (ℝ → X)}
    (hs : ExtendsBicombing C σ) (x y z : X) :
    Joint (σ x y) (fun _ => z) := by
  intro a ha b hb u hu v hv t ht
  have h := hs.joint x y z z _ ha _ hb _ zeroI _ zeroI _ ht
  rw [mix_same, (hs.geodesic z z).1] at h
  exact h

theorem lift {i : X → Y} (h : Hyper Y) (he : Isometry i) (ht : Tight i)
    {σ : X → X → ℝ → X} {C : Set (ℝ → X)} (hs : ExtendsBicombing C σ) :
    ∃ τ : Y → Y → ℝ → Y, ExtendsBicombing ∅ τ ∧
      ∀ x y : X, ∀ t ∈ I, τ (i x) (i y) t = i (σ x y t) := by
  let D : Set (ℝ → Y) := {p | (∃ z : Y, p = fun _ => z) ∨
    (∃ x y : X, p = i ∘ σ x y)}
  have hd : Compatible D := by
    refine ⟨fun z => Or.inl ⟨z,rfl⟩, ?_⟩
    rintro _ (⟨z,rfl⟩ | ⟨x,y,rfl⟩) _ (⟨w,rfl⟩ | ⟨a,b,rfl⟩)
    · intro _ _ _ _ _ _ _ _ t _
      exact (mix_same _ t).symm.le
    · intro s hs' l hl u hu v hv t h₁
      simp only [Function.comp_apply]
      rw [dist_comm z, dist_comm z, dist_comm z]
      exact straight_lift h he ht (joint_const hs a b) z _ hu _ hv _ hs' _ hl _ h₁
    · exact straight_lift h he ht (joint_const hs x y) w
    · intro s hs' l hl u hu v hv t h₁
      simp only [Function.comp_apply, he.dist_eq]
      exact hs.joint x y a b _ hs' _ hl _ hu _ hv _ h₁
  obtain ⟨τ, hτ⟩ := extension h hd
  refine ⟨τ, ⟨hτ.geodesic, hτ.reversible, hτ.consistent, hτ.conical,
    hτ.joint, fun _ h₁ => False.elim h₁⟩, ?_⟩
  intro x y t h₁
  have hh := hτ.prescribed (i ∘ σ x y) (Or.inr ⟨x,y,rfl⟩) t h₁
  simpa only [Function.comp_apply, (hs.geodesic x y).1, (hs.geodesic x y).2.1] using hh

end Bic
