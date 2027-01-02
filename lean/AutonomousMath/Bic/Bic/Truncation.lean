import Bic.Transport
import Bic.Visual

/-! # Comparison at a fixed time by one distant projection -/
noncomputable section
open Set Filter Topology
namespace Bic.Rank.Radial

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {o : X} {p : Y} {F : X → Y} {e t r ε : ℝ}
variable {A : Radial X o} {B : Radial Y p}

/-- The time threshold is independent of the final point. -/
def CompatibleMap (A : Radial X o) (B : Radial Y p) (F : X → Y) : Prop :=
  ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, ∀ x,
    dist (B.path (F (A.path x r)) t) (B.path (F x) t) ≤ ε

lemma Tracks.compatible (h : A.Tracks B F) (hf : Rough F e) : A.CompatibleMap B F := by
  intro t ε hε
  rcases le_or_gt t 0 with ht|ht
  · exact Eventually.of_forall fun r x => by rw [B.start _ _ ht,B.start _ _ ht,dist_self]; exact hε.le
  let E := max e (dist (F o) p)
  have rad := (hf.mono (le_max_left e (dist (F o) p))).radial (le_max_right _ _)
  obtain ⟨R,hR,h₁⟩ := h (ε/(4*t)) (by positivity)
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (2*t),eventually_ge_atTop (4*E)]
    with r hr ht' hE
  intro x
  have hr' := hR.trans_le hr
  rcases le_total (dist o x) r with hx|hx
  · rw [A.stop x _ hx,dist_self]; exact hε.le
  have h₂ : r/2 ≤ dist p (F (A.path x r)) := by
    have hlow := (abs_le.mp (rad (A.path x r))).1
    rw [(A.position _ hr'.le hx).1] at hlow
    unfold E at hE
    linarith only [hlow,hE]
  have h₃ : r/2 ≤ dist p (B.path (F x) r) := by
    rw [B.radius _ hr'.le]
    unfold E at hE
    exact le_min (by linarith) (by linarith only [hx,hE,(abs_le.mp (rad x)).1])
  have h₄ := B.radial_bound _ _ ht.le (by linarith : t ≤ r/2) h₂ h₃
  rw [B.nested _ _ _ (by linarith : t ≤ r)] at h₄
  apply le_of_mul_le_mul_left _ (by linarith : 0 < r/2)
  apply h₄.trans
  apply (mul_le_mul_of_nonneg_left (h₁ r hr x) (by linarith : 0 ≤ 2*t)).trans_eq
  field_simp
  norm_num

lemma CompatibleMap.cauchy (h : A.CompatibleMap B F) (z : A.Visual) (t : ℝ) :
    CauchySeq (fun r => B.path (F (z.val r)) t) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h t (ε/3) (by linarith))
  refine ⟨R,fun r hr s hs => ?_⟩
  have h₁ := hR R le_rfl (z.val r)
  have h₂ := hR R le_rfl (z.val s)
  rw [z.property _ _ hr] at h₁
  rw [z.property _ _ hs] at h₂
  linarith only [hε,h₁,h₂,dist_triangle_left (B.path (F (z.val r)) t)
    (B.path (F (z.val s)) t) (B.path (F (z.val R)) t)]

variable [CompleteSpace Y]

def CompatibleMap.value (h : A.CompatibleMap B F) (z : A.Visual) (t : ℝ) : Y :=
  Classical.choose (cauchySeq_tendsto_of_complete (h.cauchy z t))

lemma CompatibleMap.limit (h : A.CompatibleMap B F) (z : A.Visual) (t : ℝ) :
    Tendsto (fun r => B.path (F (z.val r)) t) atTop (𝓝 (h.value z t)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (h.cauchy z t))

def CompatibleMap.lift (h : A.CompatibleMap B F) (z : A.Visual) : B.Visual :=
  ⟨h.value z,fun t s hts =>
    tendsto_nhds_unique_of_eventuallyEq
      (((B.uniform_projection t).continuous.tendsto _).comp (h.limit z s))
      (h.limit z t) (Eventually.of_forall fun r => B.nested (F (z.val r)) t s hts)⟩

lemma CompatibleMap.point (h : A.CompatibleMap B F) (x : X) :
    h.lift (A.point x) = B.point (F x) := by
  refine Subtype.ext (funext fun t => ?_)
  exact tendsto_nhds_unique_of_eventuallyEq (h.limit (A.point x) t)
    tendsto_const_nhds ((eventually_ge_atTop (dist o x)).mono fun r hr => by
      change B.path (F (A.path x r)) t = B.path (F x) t
      rw [A.stop x r hr])

lemma CompatibleMap.estimate (h : A.CompatibleMap B F) (t : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ z : A.Visual, dist (B.path (F (z.val r)) t) ((h.lift z).val t) ≤ ε := by
  filter_upwards [h t ε hε] with r hr
  intro z
  apply le_of_tendsto (tendsto_const_nhds.dist (h.limit z t))
  filter_upwards [eventually_ge_atTop r] with s hs
  simpa only [z.property _ _ hs] using hr (z.val s)

end Bic.Rank.Radial
