import Bic.SectorGap

/-! # A single proper space with critical packing growth and two different boundaries -/
noncomputable section
open Set
namespace Bic
variable {X : Type*} [MetricSpace X]

def UnitSeparated (o : X) (R : ℝ) (S : Finset X) : Prop :=
  (∀ x ∈ S, dist x o ≤ R) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y

def CriticalPacking (o : X) : Prop :=
  (∀ R ≥ (1:ℝ), ∀ S, UnitSeparated o R S →
      Real.log (S.card:ℝ) ≤ 5252 * Real.log 2 * Real.sqrt R) ∧
  ∀ R ≥ (2:ℝ)^120, ∃ S, UnitSeparated o R S ∧
      Real.sqrt R * (Real.log 2/2^60) ≤ Real.log (S.card:ℝ)

set_option maxRecDepth 4096 in
theorem Sector.critical {i : Sector → X} (hi : Model i) (h : Hyper X) (ht : Tight i) :
    CriticalPacking (i o) := by
  classical
  refine ⟨fun _ hr S hS => Arc.log_card hi h ht hr S hS.1 hS.2,?_⟩
  intro R hr
  have hp : 0 < R := by linarith
  have he : (2:ℝ)^60 ≤ Real.sqrt R := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hp.le,← pow_mul]; exact hr
  let n := ⌊Real.sqrt R/2^60⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; simpa using he)
  have hd : (n:ℝ)*2^60 ≤ Real.sqrt R := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have hn' : (2:ℝ)^120*(n:ℝ)^2 ≤ R := by
    have hg := pow_le_pow_left₀ (by positivity) hd 2
    rw [mul_pow,← pow_mul,Real.sq_sqrt hp.le,mul_comm] at hg
    exact hg
  obtain ⟨f,hf,hu⟩ := binary_at hi h ht hp hn hn'
  have hin : Function.Injective f := by
    intro a b hab
    by_contra hh
    have hw := hu a b hh
    rw [hab,dist_self] at hw
    exact zero_ne_one hw
  refine ⟨Finset.univ.image f,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
    apply hf
  · intro x hx y hy hne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hu u v (fun he => hne (congrArg f he))).ge
  · rw [Finset.card_image_of_injective _ hin,Finset.card_univ,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
      Nat.cast_add,Nat.cast_one]
    have hl : Real.sqrt R/2^60 < (n:ℝ)+1 := Nat.lt_floor_add_one (Real.sqrt R/2^60)
    rw [← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hl.le (Real.log_pos (by norm_num)).le

/-- The example is built only once. The two choices and the packing bounds
use the same basepoint and metric. The quadratic choice comes first here. -/
theorem critical_switch :
    ∃ X : Type, ∃ _ : MetricSpace X, ProperSpace X ∧ Hyper X ∧
    ∃ (o : X) (σ τ : X → X → ℝ → X), CriticalPacking o ∧
      ExtendsBicombing ∅ σ ∧ ExtendsBicombing ∅ τ ∧
      (∃ z, BasedRay σ o z) ∧
      (∀ z w, BasedRay σ o z → BasedRay σ o w → ∀ r : ℝ, 0 ≤ r → z r = w r) ∧
      (∀ x, dist x o = 1 → ∃ z, BasedRay τ o z ∧ z 1 = x) ∧
      (∀ z w, BasedRay τ o z → BasedRay τ o w → ∀ t : ℝ, 0 ≤ t →
        dist (z t) (w t) = t * dist (z 1) (w 1)) ∧
      Hyper {z : X // dist z o = 1} ∧
      ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Filter.Tendsto δ Filter.atTop (nhds 0) ∧
        ∃ f : Box δ → X, (∀ a, dist (f a) o = 1) ∧
          ∀ a b, dist (f a) (f b) = BoxGap a b := by
  have : Nonempty Sector := ⟨Sector.o⟩
  obtain ⟨X,m,h,i,hi,ht⟩ :=
    pseudoHull Sector Sector.gauge Sector.gauge_self Sector.gauge_comm Sector.gauge_tri
  have hr : Sector.Model i := hi
  obtain ⟨σ,hσ,hs⟩ := hr.select ht h true
  obtain ⟨τ,hτ,hf⟩ := hr.select ht h false
  have hc := Sector.cone h hr ht hτ hf
  exact ⟨X,m,Sector.proper hi h ht,h,i Sector.o,σ,τ,Sector.critical hr h ht,hσ,hτ,
    Sector.axis_ray hr hs,Sector.only_one h hr ht hσ hs,hc.realizes,
    fun _ _ hz hw => hc.ray_scale hz hw, Sector.sphere_hyper hr h ht,
    Sector.width,fun j => (Sector.width_bound j).1,Sector.width_zero,Sector.sphere_cube hr h⟩

end Bic
