import Bic.SparseBoundary

/-! # Continuity at infinite paths for discontinuous rough isometries -/
noncomputable section
open Filter Topology
namespace Bic.Rank.Radial

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
  {o : X} {p : Y} {F : X → Y} {e : ℝ} {A : Radial X o} {B : Radial Y p}

lemma CompatibleMap.atInfinity (h : A.CompatibleMap B F) (hf : Rough F e)
    {v : A.Visual} (hv : A.Infinite v) : ContinuousAt h.lift v := by
  refine tendsto_subtype_rng.mpr ?_
  change ContinuousAt (fun u => (h.lift u).val) v
  apply continuousAt_pi.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := max (max t 1) (8*|t| * (1+e)/ε)
  have hR : 0 < R := by unfold R; positivity
  have ht : t ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨s,hs,hs'⟩ := ((h.estimate t (by linarith : 0 < ε/4)).and
    (eventually_ge_atTop (R+dist p (F o)+e+1))).exists
  have he := hf.nonneg
  have hsp : 0 ≤ s := by linarith only [hs',hR,he,dist_nonneg (x := p) (y := F o)]
  have near : ∀ᶠ u in 𝓝 v, dist (u.val s) (v.val s) < 1 :=
    Metric.tendsto_nhds.mp (A.coord s).continuous.continuousAt 1 one_pos
  filter_upwards [near] with u hu
  rcases le_or_gt t 0 with hn|hn
  · have h₀ (x : B.Visual) : x.val t = p :=
      (x.property t t le_rfl).symm.trans (B.start _ _ hn)
    rw [h₀,h₀,dist_self]
    exact hε
  have far (x : X) (hx : s ≤ dist o x + 1) : R ≤ dist p (F x) := by
    linarith only [hx,hs',hf.ge o x,dist_triangle_left (F o) (F x) p]
  have hb := B.radial_bound (F (u.val s)) (F (v.val s)) hn.le ht
    (far _ (by linarith only [dist_triangle o (u.val s) (v.val s),hv s hsp,hu]))
    (far _ (by linarith only [hv s hsp]))
  have hh : 8*t*(1+e) ≤ R*ε := by
    rw [← abs_of_pos hn]
    exact (div_le_iff₀ hε).mp (le_max_right _ _)
  have h₁ : dist (B.path (F (u.val s)) t) (B.path (F (v.val s)) t) ≤ ε/4 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [hb,hh,mul_le_mul_of_nonneg_left (hf.le (u.val s) (v.val s)) hn.le,
      mul_le_mul_of_nonneg_left hu.le hn.le]
  have hh' := hs u
  rw [dist_comm] at hh'
  linarith only [hh',h₁,hs v,hε,dist_triangle4 ((h.lift u).val t)
    (B.path (F (u.val s)) t) (B.path (F (v.val s)) t) ((h.lift v).val t)]

end Bic.Rank.Radial
