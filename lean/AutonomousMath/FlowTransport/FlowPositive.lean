import FlowLift
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi

/-! A positive representation for linear programs having a strict dual
feasibility point. Used for metric transport and path-flow feasibility. -/
noncomputable section
namespace FlowLift
open Finset

theorem positive_representation {X J : Type} [AddCommGroup X] [Module ℝ X] [Fintype J]
    (L : X →ₗ[ℝ] (J → ℝ)) (b : X →ₗ[ℝ] ℝ)
    (strict : ∃ x, ∀ j, 1 ≤ L x j)
    (hb : ∀ x, (∀ j, 0 ≤ L x j) → 0 ≤ b x) :
    ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ x, (∑ j, p j * L x j) = b x := by
  classical
  let s : PointedCone ℝ (X × (J → ℝ)) :=
    { carrier := {z | ∀ j, 0 ≤ z.2 j}
      zero_mem' := fun _ => le_rfl
      add_mem' := fun ha hb j => add_nonneg (ha j) (hb j)
      smul_mem' := fun c _ h j => mul_nonneg c.property (h j) }
  let T := (LinearMap.id : X →ₗ[ℝ] X).prod L
  let f : (X × (J → ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range T, (b.comp (LinearMap.fst ℝ X (J → ℝ))).comp
      (LinearMap.range T).subtype⟩
  have hnonneg : ∀ z : f.domain, (z : X × (J → ℝ)) ∈ s → 0 ≤ f z := by
    rintro ⟨z, x, rfl⟩ h
    exact hb x h
  have hdense : ∀ y, ∃ z : f.domain, (z : X × (J → ℝ)) + y ∈ s := by
    intro y
    obtain ⟨x, hx⟩ := strict
    let c := ∑ j, |y.2 j|
    have hc : 0 ≤ c := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨⟨T (c • x), c • x, rfl⟩, ?_⟩
    intro j
    change 0 ≤ L (c • x) j + y.2 j
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have h : |y.2 j| ≤ c := single_le_sum (f := fun j => |y.2 j|)
      (fun _ _ => abs_nonneg _) (mem_univ j)
    linarith [neg_le_abs (y.2 j), mul_le_mul_of_nonneg_left (hx j) hc]
  obtain ⟨g, hg, hg0⟩ := riesz_extension s f hnonneg hdense
  have vanish (x : X) : g (x, 0) = 0 := by
    have h : 0 ≤ g (x, 0) := hg0 _ (fun _ => le_rfl)
    have h' : 0 ≤ g (-(x, 0)) := hg0 _ (by simp [s])
    rw [map_neg] at h'
    exact le_antisymm (neg_nonneg.mp h') h
  let v : J → X × (J → ℝ) := fun j => (0, fun k => if j = k then 1 else 0)
  refine ⟨fun j => g (v j), fun j => hg0 _ (fun k => ?_), fun x => ?_⟩
  · change (0 : ℝ) ≤ if j = k then 1 else 0
    split <;> simp
  have hex : T x = (x, 0) + ∑ j, L x j • v j := by
    ext k <;> simp [T, v, Prod.fst_sum, Prod.snd_sum]
  have h : g (T x) = b x := hg ⟨T x, x, rfl⟩
  rw [hex, map_add, vanish, zero_add, map_sum] at h
  simpa only [map_smul, smul_eq_mul, mul_comm] using h

#print axioms positive_representation
end FlowLift
