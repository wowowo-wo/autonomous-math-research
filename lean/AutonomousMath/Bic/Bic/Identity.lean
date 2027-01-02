import Bic.RayDistance
import Bic.Bicombing
import Mathlib.Data.Fintype.BigOperators

/-! # Extension of the identity under the unit packing hypothesis -/
noncomputable section
open Filter Set Topology
namespace Bic.Rank
variable {X : Type*} [MetricSpace X] {o : X}

theorem Hyperconvex.complete (h : Hyperconvex X) : CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let B : Set (X × ℝ) := {b | ∃ n, b.1 = u n ∧ ∀ m ≥ n, dist (u n) (u m) < b.2}
  have hb : ∀ b ∈ B, ∀ c ∈ B, dist b.1 c.1 ≤ b.2+c.2 := by
    rintro b ⟨n,hn,hs⟩ c ⟨m,hm,ht⟩
    rw [hn,hm]
    linarith only [dist_triangle_right (u n) (u m) (u (max n m)),
      hs _ (le_max_left n m),ht _ (le_max_right n m)]
  obtain ⟨x,hx⟩ := h B hb
  refine ⟨x,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : dist x (u n) ≤ ε/2 := hx (u n,ε/2) ⟨n,rfl,fun m hm => hN n hn m (hn.trans hm)⟩
  rw [dist_comm]
  linarith

/-- Logarithmic growth of packing numbers, tested on all finite separated sets. -/
def PackingGrowth (o : X) : Prop :=
  ∃ K α R₀ : ℝ, 0 ≤ α ∧ α < 1/2 ∧ ∀ R ≥ R₀, ∀ S : Finset X,
    (∀ x ∈ S, dist x o ≤ R) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) →
      Real.log (S.card:ℝ) ≤ K*R^α

theorem PackingGrowth.sparse (h : PackingGrowth o) : Sparse o := by
  classical
  obtain ⟨K,α,R₀,hα,hα',hh⟩ := h
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max 1 (K/Real.log 2),α,max R₀ 1,le_max_left _ _,hα,hα',?_⟩
  rintro R hR s hs n ⟨f,hf,hd⟩
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have hu := hd i j hn
    rw [he,dist_self] at hu
    linarith
  have hw := hh R (max_le_iff.mp hR).1 (Finset.univ.image f) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hf i) (by
    intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact hs.trans_eq (hd _ _ (fun h => hne (congrArg f h))).symm)
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hw
  have hR' := (max_le_iff.mp hR).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤ R^α))
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  exact hw

theorem growth_closure (hc : Hyperconvex X) (h : PackingGrowth o)
    (A D : Comb X) (p q : X) :
    ∃ φ : (A.radial p).Visual ≃ᵤ (D.radial q).Visual,
      (∀ x, φ ((A.radial p).point x) = (D.radial q).point x) ∧
      ∀ f : (A.radial p).Visual → (D.radial q).Visual, Continuous f →
        (∀ x, f ((A.radial p).point x) = (D.radial q).point x) → f = φ := by
  let _ := hc.complete
  exact Radial.sparse_closure hc h.sparse _ _

end Bic.Rank
