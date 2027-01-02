import Bic.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Basic

/-! # From local midpoint tests to convexity on segments

The interval maximum principle uses just one symmetric step at each point of
strict chord violation. The size of this step need not be uniform. For a
family of quadratic corrections the region on which the conclusion holds
stays fixed while the correction tends to zero.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Bic

section Chord

private theorem continuous_mix_parameter (a b : ℝ) : Continuous (mix a b) := by
  unfold mix
  exact ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

/-- The leftmost maximizer exists even when continuity is only known on I. -/
theorem leftmost_maximizer {F : ℝ → ℝ} (hc : ContinuousOn F I) :
    ∃ x ∈ I, (∀ y ∈ I, F y ≤ F x) ∧ ∀ y ∈ I, y < x → F y < F x := by
  have hk : IsCompact I := isCompact_Icc
  obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn ⟨0,zeroI⟩ hc
  let S := {t | t ∈ I ∧ F t = F z}
  have hS : IsClosed S := (show IsClosed I from isClosed_Icc).isClosed_eq hc continuousOn_const
  have hK : IsCompact S := hk.of_isClosed_subset hS (fun _ ht => ht.1)
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn ⟨z,hz,rfl⟩ continuous_id.continuousOn
  refine ⟨x,hx.1,?_,?_⟩
  · intro y hy
    rw [hx.2]
    exact hm hy
  · intro y hy hyx
    rw [hx.2]
    refine lt_of_le_of_ne (hm hy) ?_
    intro he
    have hxy : x ≤ y := hmin (show y ∈ S from ⟨hy,he⟩)
    exact hyx.not_ge hxy

/-- At each point above the chord it suffices to know the midpoint inequality
for a single positive symmetric step whose two endpoints lie in I. -/
theorem chord_of_local_midpoint {F : ℝ → ℝ} (hc : ContinuousOn F I)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → mix (F 0) (F 1) t < F t →
      ∃ h : ℝ, 0 < h ∧ t-h ∈ I ∧ t+h ∈ I ∧ 2 * F t ≤ F (t-h) + F (t+h)) :
    ∀ t ∈ I, F t ≤ mix (F 0) (F 1) t := by
  let A := mix (F 0) (F 1)
  let H := fun t => F t - A t
  have hH : ContinuousOn H I := hc.sub (continuous_mix_parameter _ _).continuousOn
  obtain ⟨x,hx,hmax,hleft⟩ := leftmost_maximizer hH
  intro t ht
  by_contra! hn
  have hp : 0 < H x := (sub_pos.mpr hn).trans_le (hmax t ht)
  have h₀ : 0 < x := lt_of_le_of_ne hx.1 (by
    rintro rfl
    simp [H,A] at hp)
  have h₁ : x < 1 := lt_of_le_of_ne hx.2 (by
    rintro rfl
    simp [H,A] at hp)
  obtain ⟨h,hh,hl,hr,hmid⟩ := hm x h₀ h₁ (sub_pos.mp hp)
  have hlt := hleft (x-h) hl (sub_lt_self _ hh)
  have hle := hmax (x+h) hr
  unfold H A mix at hlt hle
  linarith only [hlt,hle,hmid]

/-- A convenient form for a direction-dependent range of permitted steps. -/
theorem chord_of_small_midpoints {F : ℝ → ℝ} (hc : ContinuousOn F I)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → mix (F 0) (F 1) t < F t →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → t-h ∈ I → t+h ∈ I →
        2 * F t ≤ F (t-h) + F (t+h)) :
    ∀ t ∈ I, F t ≤ mix (F 0) (F 1) t := by
  apply chord_of_local_midpoint hc
  intro t ht ht' hv
  obtain ⟨δ,hδ,hs⟩ := hm t ht ht' hv
  obtain ⟨h,hh,hmin⟩ := exists_between (lt_min hδ (lt_min ht (sub_pos.mpr ht')))
  obtain ⟨hd,hmin'⟩ := lt_min_iff.mp hmin
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hmin'
  have h₀ : t-h ∈ I := ⟨sub_nonneg.mpr hl.le, (sub_lt_self _ hh).le.trans ht'.le⟩
  have h₁ : t+h ∈ I := ⟨(add_pos ht hh).le, by linarith only [hr]⟩
  exact ⟨h,hh,h₀,h₁,hs h hh hd h₀ h₁⟩

end Chord

section Segments

/-- Joint convexity on the unit square. -/
def SqConvex (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ I, ∀ v ∈ I, ∀ t ∈ I,
    f (mix a b t) (mix u v t) ≤ mix (f a u) (f b v) t

/-- Membership of an entire segment, including its endpoints. -/
def SqSegment (Ω : Set (ℝ × ℝ)) (a b u v : ℝ) : Prop :=
  ∀ t ∈ I, (mix a b t, mix u v t) ∈ Ω

/-- Joint convexity along every segment contained in Ω. No convexity or
openness of Ω is required. This applies in particular to balls and rectangles. -/
def SqConvexOn (Ω : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b u v, SqSegment Ω a b u v → ∀ t ∈ I,
    f (mix a b t) (mix u v t) ≤ mix (f a u) (f b v) t

abbrev SqContinuousOn (Ω : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) Ω

/-- The radius is chosen after the two components of the direction. Only
steps with both endpoints in the region are tested. -/
def CenteredWithin (Ω : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ p q : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
    (x - h*p, y - h*q) ∈ Ω → (x + h*p, y + h*q) ∈ Ω →
    2 * f x y ≤ f (x - h*p) (y - h*q) + f (x + h*p) (y + h*q)

def CenteredOn (Ω : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, (x,y) ∈ Ω → CenteredWithin Ω f x y

variable {Ω Λ : Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ} {a b u v : ℝ}

theorem SqSegment.left (h : SqSegment Ω a b u v) : (a,u) ∈ Ω := by
  simpa using h 0 zeroI

theorem SqSegment.right (h : SqSegment Ω a b u v) : (b,v) ∈ Ω := by
  simpa using h 1 oneI

theorem SqSegment.mono (h : SqSegment Ω a b u v) (hs : Ω ⊆ Λ) :
    SqSegment Λ a b u v := fun t ht => hs (h t ht)

theorem SqConvexOn.mono (hf : SqConvexOn Ω f) (hs : Λ ⊆ Ω) :
    SqConvexOn Λ f := fun a b u v h => hf a b u v (h.mono hs)

theorem SqSegment.of_convex (hΩ : Convex ℝ Ω) (ha : (a,u) ∈ Ω) (hb : (b,v) ∈ Ω) :
    SqSegment Ω a b u v := by
  intro t ht
  exact hΩ ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem SqConvexOn.chord (hf : SqConvexOn Ω f) (hΩ : Convex ℝ Ω)
    (ha : (a,u) ∈ Ω) (hb : (b,v) ∈ Ω) (t : ℝ) (ht : t ∈ I) :
    f (mix a b t) (mix u v t) ≤ mix (f a u) (f b v) t :=
  hf a b u v (SqSegment.of_convex hΩ ha hb) t ht

theorem unitSquare_segment (ha : a ∈ I) (hb : b ∈ I) (hu : u ∈ I) (hv : v ∈ I) :
    SqSegment (I ×ˢ I) a b u v := fun _ ht => ⟨mix_mem ha hb ht, mix_mem hu hv ht⟩

theorem sqConvex_iff_on : SqConvex f ↔ SqConvexOn (I ×ˢ I) f := by
  constructor
  · intro h a b u v hs
    exact h a hs.left.1 b hs.right.1 u hs.left.2 v hs.right.2
  · intro h a ha b hb u hu v hv
    exact h a b u v (unitSquare_segment ha hb hu hv)

theorem SqSegment.continuous (hs : SqSegment Ω a b u v) (hf : SqContinuousOn Ω f) :
    ContinuousOn (fun t => f (mix a b t) (mix u v t)) I :=
  hf.comp' ((continuous_mix_parameter a b).prodMk
    (continuous_mix_parameter u v)).continuousOn (fun t ht => hs t ht)

/-- Passing from the vector test to the scalar chord parameter. -/
theorem SqSegment.centered (hs : SqSegment Ω a b u v) {t : ℝ}
    (hm : CenteredWithin Ω f (mix a b t) (mix u v t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → t-h ∈ I → t+h ∈ I →
      2 * f (mix a b t) (mix u v t) ≤
        f (mix a b (t-h)) (mix u v (t-h)) + f (mix a b (t+h)) (mix u v (t+h)) := by
  obtain ⟨δ,hδ,hstep⟩ := hm (b-a) (v-u)
  refine ⟨δ,hδ,?_⟩
  intro h hh hd hl hr
  have left (c d : ℝ) : mix c d (t-h) = mix c d t - h * (d-c) := by unfold mix; ring
  have right (c d : ℝ) : mix c d (t+h) = mix c d t + h * (d-c) := by unfold mix; ring
  rw [left, left, right, right]
  exact hstep h hh hd (by simpa only [left] using hs _ hl)
    (by simpa only [right] using hs _ hr)

/-- A midpoint test is needed only where the value beats a lower competitor
whose values are dominated by the chord on this segment. -/
theorem segment_of_small_midpoints
    (hf : ContinuousOn (fun t => f (mix a b t) (mix u v t)) I)
    (hg : ∀ t ∈ I, g (mix a b t) (mix u v t) ≤ mix (f a u) (f b v) t)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → g (mix a b t) (mix u v t) < f (mix a b t) (mix u v t) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → t-h ∈ I → t+h ∈ I →
        2 * f (mix a b t) (mix u v t) ≤
          f (mix a b (t-h)) (mix u v (t-h)) + f (mix a b (t+h)) (mix u v (t+h))) :
    ∀ t ∈ I, f (mix a b t) (mix u v t) ≤ mix (f a u) (f b v) t := by
  have h := chord_of_small_midpoints hf
  simp only [mix_zero, mix_one] at h
  apply h
  intro t ht ht' hlt
  exact hm t ht ht' ((hg t ⟨ht.le, ht'.le⟩).trans_lt hlt)

/-- Main square maximum lemma, with tests phrased directly on each segment. -/
theorem sqConvex_of_segment_midpoint (hf : SqContinuousOn (I ×ˢ I) f) (hg : SqConvex g)
    (hle : ∀ x ∈ I, ∀ y ∈ I, g x y ≤ f x y)
    (hm : ∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ I, ∀ v ∈ I, ∀ t : ℝ, 0 < t → t < 1 →
      g (mix a b t) (mix u v t) < f (mix a b t) (mix u v t) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → t-h ∈ I → t+h ∈ I →
        2 * f (mix a b t) (mix u v t) ≤
          f (mix a b (t-h)) (mix u v (t-h)) + f (mix a b (t+h)) (mix u v (t+h))) :
    SqConvex f := by
  intro a ha b hb u hu v hv
  apply segment_of_small_midpoints (g := g)
    ((unitSquare_segment ha hb hu hv).continuous hf) _ (hm a ha b hb u hu v hv)
  intro t ht
  exact (hg a ha b hb u hu v hv t ht).trans (mix_mono ht (hle _ ha _ hu) (hle _ hb _ hv))

theorem sqConvexOn_of_centered_above (hf : SqContinuousOn Ω f) (hg : SqConvexOn Ω g)
    (hle : ∀ x y, (x,y) ∈ Ω → g x y ≤ f x y)
    (hm : ∀ x y, (x,y) ∈ Ω → g x y < f x y → CenteredWithin Ω f x y) :
    SqConvexOn Ω f := by
  intro a b u v hs
  apply segment_of_small_midpoints (g := g) (hs.continuous hf)
  · intro t ht
    exact (hg a b u v hs t ht).trans
      (mix_mono ht (hle _ _ hs.left) (hle _ _ hs.right))
  · intro t ht ht' he
    exact hs.centered (hm _ _ (hs t ⟨ht.le,ht'.le⟩) he)

theorem sqConvex_of_centered_above (hf : SqContinuousOn (I ×ˢ I) f) (hg : SqConvex g)
    (hle : ∀ x ∈ I, ∀ y ∈ I, g x y ≤ f x y)
    (hm : ∀ x ∈ I, ∀ y ∈ I, g x y < f x y → CenteredWithin (I ×ˢ I) f x y) :
    SqConvex f :=
  sqConvex_iff_on.mpr (sqConvexOn_of_centered_above hf (sqConvex_iff_on.mp hg)
    (fun x y h => hle x h.1 y h.2) (fun x y h => hm x h.1 y h.2))

/-- In the absence of a competitor, all local tests imply convexity along
every segment contained in the region. -/
theorem sqConvexOn_of_centered (hf : SqContinuousOn Ω f) (hm : CenteredOn Ω f) :
    SqConvexOn Ω f := by
  intro a b u v hs
  have h := chord_of_small_midpoints (hs.continuous hf)
  simp only [mix_zero, mix_one] at h
  exact h (fun t ht ht' _ => hs.centered (hm _ _ (hs t ⟨ht.le,ht'.le⟩)))

end Segments

section LocalBranch

variable {Ω Λ : Set (ℝ × ℝ)} {f g k : ℝ → ℝ → ℝ} {x y : ℝ}

/-- Every given direction stays in a neighborhood for a short symmetric segment. -/
theorem neighborhood_segments (hn : Λ ∈ 𝓝 (x,y)) (p q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      SqSegment Λ (x - h*p) (x + h*p) (y - h*q) (y + h*q) := by
  let line := fun s : ℝ => (x + s*p, y + s*q)
  have hc : Continuous line :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hne : Λ ∈ 𝓝 (line 0) := by simpa [line] using hn
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto 0) hne)
  refine ⟨δ,hδ,?_⟩
  intro h hh hd t ht
  have h₀ : -h ≤ h := by linarith only [hh]
  have hl := mix_mono ht (le_refl (-h)) h₀
  have hr := mix_mono ht h₀ (le_refl h)
  rw [mix_same] at hl hr
  have hm : mix (-h) h t ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(neg_lt_neg hd).trans_le hl, hr.trans_lt hd⟩
  have he (a b : ℝ) : mix (a - h*b) (a + h*b) t = a + mix (-h) h t * b := by
    unfold mix
    ring
  rw [he,he]
  exact hs hm

theorem SqConvexOn.centeredWithin_of_nhds (hk : SqConvexOn Λ k) (hn : Λ ∈ 𝓝 (x,y))
    (hc : f x y ≤ k x y) (hle : ∀ a b, (a,b) ∈ Λ → (a,b) ∈ Ω → k a b ≤ f a b) :
    CenteredWithin Ω f x y := by
  intro p q
  obtain ⟨δ,hδ,hs⟩ := neighborhood_segments hn p q
  refine ⟨δ,hδ,?_⟩
  intro h hh hd hl hr
  have hseg := hs h hh hd
  have ht : (1/2 : ℝ) ∈ I := by constructor <;> norm_num
  have hm := (hk _ _ _ _ hseg _ ht).trans
    (mix_mono ht (hle _ _ hseg.left hl) (hle _ _ hseg.right hr))
  have he (a b : ℝ) : mix (a - h*b) (a + h*b) (1/2) = a := by unfold mix; ring
  rw [he, he] at hm
  unfold mix at hm
  linarith only [hc,hm]

theorem SqConvexOn.centeredOn_of_open (hf : SqConvexOn Ω f) (ho : IsOpen Ω) :
    CenteredOn Ω f := fun _ _ h =>
  hf.centeredWithin_of_nhds (ho.mem_nhds h) le_rfl (fun _ _ _ _ => le_rfl)

/-- Gluing a maximum. Above the lower convex competitor, a local branch that
touches the final function from below gives exactly the required test.
Continuity is required only of the final function on the square. -/
theorem sqConvex_of_local_branch (hf : SqContinuousOn (I ×ˢ I) f) (hg : SqConvex g)
    (hle : ∀ x ∈ I, ∀ y ∈ I, g x y ≤ f x y)
    (hl : ∀ x ∈ I, ∀ y ∈ I, g x y < f x y →
      ∃ Λ ∈ 𝓝 (x,y), ∃ k : ℝ → ℝ → ℝ, SqConvexOn Λ k ∧ f x y ≤ k x y ∧
        ∀ a b, (a,b) ∈ Λ → (a,b) ∈ I ×ˢ I → k a b ≤ f a b) :
    SqConvex f := by
  apply sqConvex_of_centered_above hf hg hle
  intro x hx y hy hxy
  obtain ⟨Λ,hn,k,hk,hc,hgk⟩ := hl x hx y hy hxy
  exact hk.centeredWithin_of_nhds hn hc hgk

end LocalBranch

section Limits

variable {Ω : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}

/-- Convexity passes to any pointwise limit on a fixed region. In particular
the functions may only eventually be convex there. -/
theorem sqConvexOn_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → ℝ → ℝ → ℝ} (hconv : ∀ᶠ i in l, SqConvexOn Ω (F i))
    (hlim : ∀ x y, (x,y) ∈ Ω → Tendsto (fun i => F i x y) l (𝓝 (f x y))) :
    SqConvexOn Ω f := by
  intro a b u v hs t ht
  have hr := ((hlim a u hs.left).const_mul (1-t)).add ((hlim b v hs.right).const_mul t)
  exact le_of_tendsto_of_tendsto (hlim _ _ (hs t ht)) hr
    (hconv.mono fun _ h => h a b u v hs t ht)

/-- Quadratic correction in the two time variables. -/
def corrected (f : ℝ → ℝ → ℝ) (K x y : ℝ) : ℝ :=
  f x y + K * (x^2 + y^2)

theorem continuousOn_corrected (hf : SqContinuousOn Ω f) (K : ℝ) :
    SqContinuousOn Ω (corrected f K) :=
  hf.add (continuous_const.mul ((continuous_fst.pow 2).add
    (continuous_snd.pow 2))).continuousOn

/-- The midpoint inequality after correction written as a bound for the
uncorrected function. -/
theorem centered_corrected_iff {x y K : ℝ} :
    CenteredWithin Ω (corrected f K) x y ↔
      ∀ p q : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
        (x-h*p, y-h*q) ∈ Ω → (x+h*p, y+h*q) ∈ Ω →
        f x y ≤ (f (x-h*p) (y-h*q) + f (x+h*p) (y+h*q)) / 2 + K * (p^2 + q^2) * h^2 := by
  unfold CenteredWithin corrected
  constructor <;> intro hm p q <;> obtain ⟨δ,hδ,hs⟩ := hm p q <;>
    refine ⟨δ,hδ,?_⟩ <;> intro h hh hd hl hr <;>
    linarith only [hs h hh hd hl hr]

/-- Vanishing curvature on a fixed region. No uniformity of the radii in
the midpoint tests is needed since we take limits only after fixing a chord. -/
theorem sqConvexOn_of_dyadic_corrections {M : ℝ}
    (hd : ∀ n : ℕ, SqConvexOn Ω (corrected f (M * (1/2 : ℝ)^n))) :
    SqConvexOn Ω f := by
  apply sqConvexOn_of_tendsto (l := atTop) (Eventually.of_forall hd)
  intro x y _
  have hh : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := (tendsto_const_nhds (x := f x y)).add ((hh.const_mul M).mul_const (x^2 + y^2))
  simpa only [corrected, mul_zero, zero_mul, add_zero] using h

/-- Simultaneous iteration for all ordered pairs of indices, with the
index-dependent domains kept fixed. The step may use convexity on every
contained chord at K and only has to give small centered tests at K/2. -/
theorem sqConvexOn_of_halving_family {ι : Type*}
    {U : ι → Set (ℝ × ℝ)} {F : ι → ℝ → ℝ → ℝ} {M : ℝ}
    (hc : ∀ i, SqContinuousOn (U i) (F i)) (hM : 0 ≤ M)
    (hstart : ∀ i, SqConvexOn (U i) (corrected (F i) M))
    (hstep : ∀ K : ℝ, 0 ≤ K → (∀ i, SqConvexOn (U i) (corrected (F i) K)) →
      ∀ i, CenteredOn (U i) (corrected (F i) (K/2))) :
    ∀ i, SqConvexOn (U i) (F i) := by
  have hd (n : ℕ) : ∀ i, SqConvexOn (U i) (corrected (F i) (M * (1/2 : ℝ)^n)) := by
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      have hK : 0 ≤ M * (1/2 : ℝ)^n := mul_nonneg hM (pow_nonneg (by norm_num) _)
      intro i
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact sqConvexOn_of_centered (continuousOn_corrected (hc i) _) (hstep _ hK ih i)
  exact fun i => sqConvexOn_of_dyadic_corrections (M := M) (fun n => hd n i)

/-- Single function version where both the starting estimate and the
improvement are phrased in terms of local centered tests. -/
theorem sqConvexOn_of_halving {M : ℝ} (hc : SqContinuousOn Ω f) (hM : 0 ≤ M)
    (hstart : CenteredOn Ω (corrected f M))
    (hstep : ∀ K : ℝ, 0 ≤ K → CenteredOn Ω (corrected f K) →
      CenteredOn Ω (corrected f (K/2))) :
    SqConvexOn Ω f := by
  have hd (n : ℕ) : CenteredOn Ω (corrected f (M * (1/2 : ℝ)^n)) := by
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact hstep _ (mul_nonneg hM (pow_nonneg (by norm_num) _)) ih
  exact sqConvexOn_of_dyadic_corrections (M := M)
    (fun n => sqConvexOn_of_centered (continuousOn_corrected hc _) (hd n))

end Limits

section Slopes

/-- The estimate supplied by the cut in a direction (1,m), before paying
the symmetric curvature bound K/2. It is used at interior points only. -/
def SlopeTest (K : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ m : ℝ, |m| ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    f x y ≤ (f (x-ρ) (y-m*ρ) + f (x+ρ) (y+m*ρ)) / 2 + K*m^2*ρ^2

variable {K x y : ℝ} {f : ℝ → ℝ → ℝ}

private theorem half_slope (hK : 0 ≤ K) (hs : SlopeTest K f x y) (m : ℝ) (hm : |m| ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      2 * corrected f (K/2) x y ≤
        corrected f (K/2) (x-ρ) (y-m*ρ) + corrected f (K/2) (x+ρ) (y+m*ρ) := by
  obtain ⟨δ,hδ,h⟩ := hs m hm
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ hd
  have h₂ : 0 ≤ 1-m^2 := by
    have h' := abs_le.mp hm
    nlinarith only [mul_nonneg (sub_nonneg.mpr h'.2) (sub_nonneg.mpr h'.1)]
  have he := mul_nonneg (mul_nonneg hK h₂) (sq_nonneg ρ)
  unfold corrected
  linarith only [he, h ρ hρ hd]

private theorem half_direction (hK : 0 ≤ K) (hs : SlopeTest K f x y)
    {p q : ℝ} (hle : |q| ≤ |p|) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      2 * corrected f (K/2) x y ≤
        corrected f (K/2) (x-h*p) (y-h*q) + corrected f (K/2) (x+h*p) (y+h*q) := by
  by_cases hp : p = 0
  · have hq : q = 0 := abs_nonpos_iff.mp (by simpa [hp] using hle)
    exact ⟨1,zero_lt_one,fun _ _ _ => by simp [hp,hq,two_mul]⟩
  have hp' := abs_pos.mpr hp
  have hm : |q/p| ≤ 1 := by rw [abs_div]; exact (div_le_one hp').mpr hle
  obtain ⟨δ,hδ,hstep⟩ := half_slope hK hs _ hm
  refine ⟨δ/|p|,div_pos hδ hp',?_⟩
  intro h hh hd
  have hs' := hstep (h*|p|) (mul_pos hh hp') ((lt_div_iff₀ hp').mp hd)
  have he : q/p*(h*p) = h*q := by field_simp
  rcases lt_or_gt_of_ne hp with hn | hn
  · rw [abs_of_neg hn, mul_neg, mul_neg, he, sub_neg_eq_add, sub_neg_eq_add,
      ← sub_eq_add_neg, ← sub_eq_add_neg, add_comm (corrected _ _ _ _)] at hs'
    exact hs'
  · rw [abs_of_pos hn, he] at hs'
    exact hs'

/-- Two slope tests suffice for arbitrary directions. The second test simply
exchanges the two coordinates. This includes the zero and vertical directions. -/
theorem centered_halved_of_slopes {Ω : Set (ℝ × ℝ)} (hK : 0 ≤ K)
    (hs : SlopeTest K f x y) (ht : SlopeTest K (fun a b => f b a) y x) :
    CenteredWithin Ω (corrected f (K/2)) x y := by
  intro p q
  rcases le_total |q| |p| with h | h
  · obtain ⟨δ,hδ,hstep⟩ := half_direction hK hs h
    exact ⟨δ,hδ,fun r hr hd _ _ => hstep r hr hd⟩
  · obtain ⟨δ,hδ,hstep⟩ := half_direction hK ht h
    refine ⟨δ,hδ,?_⟩
    intro r hr hd _ _
    have he (a b : ℝ) : corrected (fun u v => f v u) (K/2) b a = corrected f (K/2) a b := by
      unfold corrected
      rw [add_comm (b^2)]
    simpa only [he] using hstep r hr hd

end Slopes

end Bic
