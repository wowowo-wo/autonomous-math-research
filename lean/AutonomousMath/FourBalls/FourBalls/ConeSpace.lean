import FourBalls.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Pointed ultralimits at diverging scales

We keep the pseudometric on representatives. A sequence bounded on an
ultrafilter set represents the same point as a uniformly bounded one,
by replacing its terms elsewhere with the basepoints.
-/

namespace FourBalls
open Filter Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

structure ConeData (X : Type*) where
  base : ℕ → X
  scale : ℕ → ℝ
  pos : ∀ n, 0 < scale n
  grows : Tendsto scale atTop atTop
  ultra : Ultrafilter ℕ
  free : (ultra : Filter ℕ) ≤ atTop

structure Cone (D : ConeData X) where
  seq : ℕ → X
  bound : ∃ C : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ), dist (seq n) (D.base n) / D.scale n ≤ C

theorem ultra_limit {ω : Ultrafilter ℕ} {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n in (ω : Filter ℕ), |f n| ≤ C) :
    Tendsto f (ω : Filter ℕ) (𝓝 (limUnder (ω : Filter ℕ) f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
    (ω.map f) (show ∀ᶠ n in (ω : Filter ℕ), f n ∈ Set.Icc (-C) C from
      h.mono fun _ hn => abs_le.mp hn)
  have t : Tendsto f (ω : Filter ℕ) (𝓝 x) := hx
  rwa [t.limUnder_eq]

namespace Cone

variable {D : ConeData X}

def gap (p q : Cone D) (n : ℕ) : ℝ := dist (p.seq n) (q.seq n) / D.scale n

private theorem gap_triangle (p q r : Cone D) (n : ℕ) :
    p.gap r n ≤ p.gap q n + q.gap r n := by
  unfold gap
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (D.pos n).le

instance : Dist (Cone D) :=
  ⟨fun p q => limUnder (D.ultra : Filter ℕ) (p.gap q)⟩

theorem dist_limit (p q : Cone D) :
    Tendsto (p.gap q) (D.ultra : Filter ℕ) (𝓝 (dist p q)) := by
  obtain ⟨C,hp⟩ := p.bound
  obtain ⟨K,hq⟩ := q.bound
  apply ultra_limit (C := C + K)
  filter_upwards [hp,hq] with n h k
  unfold gap
  rw [abs_of_nonneg (div_nonneg dist_nonneg (D.pos n).le)]
  refine le_trans ?_ (add_le_add h k)
  rw [← add_div, dist_comm (q.seq n) (D.base n)]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (D.pos n).le

instance : PseudoMetricSpace (Cone D) where
  dist_self p := by
    apply tendsto_nhds_unique (dist_limit p p)
    exact (tendsto_const_nhds (x := (0:ℝ))).congr (fun n => by simp [gap])
  dist_comm p q := by
    apply tendsto_nhds_unique (dist_limit p q)
    exact (dist_limit q p).congr (fun n => by unfold gap; rw [dist_comm])
  dist_triangle p q r :=
    le_of_tendsto_of_tendsto (dist_limit p r) ((dist_limit p q).add (dist_limit q r))
      (Eventually.of_forall (gap_triangle p q r))

end Cone

/-- A three-dimensional sum flat with four supporting functions. -/
structure Flat (Y : Type*) [PseudoMetricSpace Y] where
  F : ℝ → ℝ → ℝ → Y
  w₁ : Y → ℝ
  w₂ : Y → ℝ
  w₃ : Y → ℝ
  w₄ : Y → ℝ
  iso : ∀ x y z u v w, dist (F x y z) (F u v w) = |x-u| + |y-v| + |z-w|
  lip₁ : ∀ p q, |w₁ p - w₁ q| ≤ dist p q
  lip₂ : ∀ p q, |w₂ p - w₂ q| ≤ dist p q
  lip₃ : ∀ p q, |w₃ p - w₃ q| ≤ dist p q
  lip₄ : ∀ p q, |w₄ p - w₄ q| ≤ dist p q
  sum : ∀ p, 0 ≤ w₁ p + w₂ p + w₃ p + w₄ p
  val₁ : ∀ x y z, w₁ (F x y z) = x+y+z
  val₂ : ∀ x y z, w₂ (F x y z) = x-y-z
  val₃ : ∀ x y z, w₃ (F x y z) = y-x-z
  val₄ : ∀ x y z, w₄ (F x y z) = z-x-y

end
end FourBalls
