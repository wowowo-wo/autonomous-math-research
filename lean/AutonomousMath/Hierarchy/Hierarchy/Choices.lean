import Hierarchy.Four
import Hierarchy.Best
import Hierarchy.Potential

/-! The choices in a connected subproblem are single rows and pair barriers.
The residual set maximizing the potential is needed only for the analysis. -/
namespace Hierarchy
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : V → Finset V)
variable (w c : V → ℝ) {N S : Finset V}

theorem stable_connected (j : Together G N)
    (tests : ∀ z, mass G L w c N - mass G L w c (N \ (N ∩ L z)) ≤
      price w N * price c (N ∩ L z)) : Stable G L w c N N := by
  intro T t ht
  rcases T.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp [price]
  obtain ⟨z,hz,r⟩ := ht
  have e : T = N ∩ L z :=
    Subset.antisymm (subset_inter t hz) fun v hv =>
      r i hi v (mem_inter.mp hv).2 (j i (t hi) v (mem_inter.mp hv).1)
  rw [e]
  exact tests z

/-- The barrier with the lowest vertex price among the balanced pairs.
The comparison uses no auxiliary residual set. -/
def Cheapest (N S : Finset V) : Prop :=
  (∃ y ∈ N, ∃ z ∈ N, S = barrier G L N y z) ∧
    Light G w (N \ S) (price w N * (99 / 100 : ℝ)) ∧
    ∀ y ∈ N, ∀ z ∈ N, Light G w (N \ barrier G L N y z) (price w N * (99 / 100 : ℝ)) →
      price c S ≤ price c (barrier G L N y z)

variable [Fintype V]
theorem cheapest_exists (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hm : 0 < price w N) (h : Together G N) (cov : Covers G L w N) :
    ∃ S, Cheapest G L w c N S := by
  classical
  obtain ⟨W,s,hl,hs,_⟩ := best_attained G L w c N (price w N / 24)
  obtain ⟨y,hy,z,hz,small,_⟩ := four_cut G L w c hw hc hm h cov s hl hs
  let F := (N ×ˢ N).filter fun p =>
    Light G w (N \ barrier G L N p.1 p.2) (price w N * (99 / 100 : ℝ))
  have hF : (y,z) ∈ F := mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,small⟩
  obtain ⟨⟨a,b⟩,hP,mn⟩ := exists_min_image F
    (fun p => price c (barrier G L N p.1 p.2)) ⟨_,hF⟩
  obtain ⟨ab,ok⟩ := mem_filter.mp hP
  obtain ⟨ha,hb⟩ := mem_product.mp ab
  exact ⟨_,⟨a,ha,b,hb,rfl⟩,ok,fun i hi k hk g =>
    mn (i,k) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hk⟩,g⟩)⟩

/-- This one barrier works at once for every light stable residual set. -/
theorem cheapest_bound (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hm : 0 < price w N) (h : Together G N) (cov : Covers G L w N)
    (hs : Cheapest G L w c N S) {W : Finset V} (s : W ⊆ N)
    (hl : Light G w W (price w N / 24)) (ht : Stable G L w c N W) :
    price w N * price c S ≤ 64 * (mass G L w c N - mass G L w c W) := by
  obtain ⟨y,hy,z,hz,small,ok⟩ := four_cut G L w c hw hc hm h cov s hl ht
  exact (mul_le_mul_of_nonneg_left (hs.2.2 y hy z hz small) hm.le).trans ok

theorem cheaper_budget (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hm : 0 < price w N) (h : Together G N) (cov : Covers G L w N)
    (hs : Cheapest G L w c N S) (st : Stable G L w c N N) :
    price w N * price c S +
      budget (mass G L w c) (best G L w c) (N \ S) (price w N * (99 / 100 : ℝ)) ≤
      budget (mass G L w c) (best G L w c) N (price w N) := by
  apply budget_balanced (mass_mono G L w c hw hc sdiff_subset)
    (fun _ => best_mono G L w c hw hc sdiff_subset le_rfl) (best_full hw hc st)
  obtain ⟨W,s,hl,ht,e⟩ := best_attained G L w c N (price w N * (99 / 100 : ℝ)^317)
  rw [e]
  exact cheapest_bound G L w c hw hc hm h cov hs s
    (fun U hu => (hl U hu).trans (shrink_317 hm.le)) ht

end Hierarchy
