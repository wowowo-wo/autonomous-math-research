import Bic.Plane
import Bic.Twin
import Mathlib.Topology.MetricSpace.Basic

/-! # Sharpness for genuine straight geodesics in metric spaces -/
noncomputable section
open Set
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} {δ L : ℝ}

lemma JL.quot (h : JL X k δ) : JL (SeparationQuotient X) k δ := by
  intro x
  choose y hy using fun i => SeparationQuotient.surjective_mk (x i)
  obtain ⟨π, hπ, hp⟩ := h y
  refine ⟨π, hπ, ?_⟩
  simp only [← hy, SeparationQuotient.dist_mk]
  exact hp

structure StraightUnit (a : ℝ → X) (L : ℝ) : Prop where
  iso : ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L, dist (a s) (a t) = |s - t|
  conv : ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
    ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → ∀ z,
    dist (a (p*s+q*t)) z ≤ p * dist (a s) z + q * dist (a t) z

lemma StraightUnit.test {a : ℝ → X} (h : StraightUnit a L) : TestPath a L := by
  refine ⟨fun s hs t ht => (h.iso s hs t ht).le, ?_⟩
  intro u r hu hv hr z
  have hm := h.conv _ ⟨hu, by linarith⟩ _ ⟨by linarith, hv⟩
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) z
  rw [show (1:ℝ)/2*(u-r)+1/2*(u+r)=u by ring] at hm
  linarith only [hm]

open Twin

theorem sharp_metric {N : ℝ} (hN : 4 ≤ N) :
    ∃ (Y : Type) (_ : MetricSpace Y), IsCompact (univ : Set Y) ∧ JL Y 3 (3/4) ∧
      ∃ a b : ℝ → Y, StraightUnit a (N^3) ∧ StraightUnit b (N^3) ∧
        a 0 = b 0 ∧ a (N^3) = b (N^3) ∧ dist (a (N^3/2)) (b (N^3/2)) = N^2/4 := by
  have h := jl_of_plane (x (hN := hN)) y (fun p q => (compare p q).1)
    (fun p q => (compare p q).2)
  let f (i : Bool) (t : ℝ) := SeparationQuotient.mk (arm hN i t)
  have hs (i : Bool) : StraightUnit (f i) (N^3) := by
    refine ⟨fun _ hs _ ht => arm_dist hN i hs ht, ?_⟩
    intro s hs t ht p q hp hq hpq z
    obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk z
    exact straight hN i hs ht hp hq hpq w
  refine ⟨SeparationQuotient (Space hN), inferInstance, ?_, h.quot, f false, f true,
    hs false, hs true, dist_eq_zero.mp (at_zero hN), dist_eq_zero.mp (at_end hN), at_mid hN⟩
  simpa only [image_univ, SeparationQuotient.surjective_mk.range_eq] using
    (Twin.compact hN).image SeparationQuotient.continuous_mk

end Bic.Rank
