import Bic.Radial

/-! # Images of straight paths under rough isometries -/
noncomputable section
open Set
namespace Bic.Rank

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
variable {F : X → Y} {e L : ℝ}

/-- Additive distortion at most e and e-dense image.
No continuity or measurability is assumed. -/
structure Rough (F : X → Y) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  distortion : ∀ x y, |dist (F x) (F y) - dist x y| ≤ e
  dense : ∀ y, ∃ x, dist (F x) y ≤ e

lemma Rough.id (X : Type*) [MetricSpace X] : Rough (fun x : X => x) 0 where
  nonneg := le_rfl
  distortion _ _ := by simp
  dense y := ⟨y,by simp⟩

lemma Rough.le (h : Rough F e) (x y : X) : dist (F x) (F y) ≤ dist x y + e := by
  linarith only [(abs_le.mp (h.distortion x y)).2]

lemma Rough.ge (h : Rough F e) (x y : X) : dist x y ≤ dist (F x) (F y) + e := by
  linarith only [(abs_le.mp (h.distortion x y)).1]

lemma Rough.mono (h : Rough F e) {e' : ℝ} (he : e ≤ e') : Rough F e' where
  nonneg := h.nonneg.trans he
  distortion x y := (h.distortion x y).trans he
  dense y := by obtain ⟨x,hx⟩ := h.dense y; exact ⟨x,hx.trans he⟩

lemma Rough.radial (h : Rough F e) {o : X} {p : Y} (hp : dist (F o) p ≤ e)
    (x : X) : |dist p (F x) - dist o x| ≤ 2*e := by
  apply abs_le.mpr
  constructor
  · linarith only [dist_triangle (F o) p (F x),h.ge o x,hp]
  · linarith only [dist_triangle_left p (F x) (F o),h.le o x,hp]

theorem Rough.image (h : Rough F e) {a : ℝ → X} (ha : TestPath a L) :
    RoughTest (F ∘ a) L (4*e) where
  speed s hs t ht := by
    simp only [Function.comp_apply]
    linarith only [h.le (a s) (a t),ha.speed s hs t ht,h.nonneg]
  mid u r hu hv hr z := by
    obtain ⟨x,hx⟩ := h.dense z
    have lo (y : X) : dist y x ≤ dist (F y) z + 2*e := by
      linarith only [h.ge y x,hx,dist_triangle_right (F y) (F x) z]
    have hi (y : X) : dist (F y) z ≤ dist y x + 2*e := by
      linarith only [h.le y x,hx,dist_triangle (F y) (F x) z]
    simp only [Function.comp_apply]
    linarith only [ha.mid u r hu hv hr x,lo (a (u-r)),lo (a (u+r)),hi (a u)]

theorem Rough.inverse (h : Rough F e) :
    ∃ G : Y → X, Rough G (3*e) ∧ (∀ y, dist (F (G y)) y ≤ e) ∧
      ∀ x, dist (G (F x)) x ≤ 2*e := by
  choose G hg using h.dense
  have hf (x) : dist (G (F x)) x ≤ 2*e := by linarith only [h.ge (G (F x)) x,hg (F x)]
  refine ⟨G,⟨by linarith [h.nonneg],?_,?_⟩,hg,hf⟩
  · intro x y
    apply abs_le.mpr
    constructor
    · linarith only [dist_triangle4 x (F (G x)) (F (G y)) y,hg x,hg y,
        dist_comm x (F (G x)),h.le (G x) (G y)]
    · linarith only [dist_triangle4 (F (G x)) x y (F (G y)),hg x,hg y,
        dist_comm y (F (G y)),h.ge (G x) (G y)]
  · intro x; exact ⟨F x, by linarith [hf x,h.nonneg]⟩

lemma TestPath.rough_of_nonneg {a : ℝ → X} (h : TestPath a L) (he : 0 ≤ e) :
    RoughTest a L e where
  speed s hs t ht := by linarith only [h.speed s hs t ht,he]
  mid u r hu hv hr z := by linarith only [h.mid u r hu hv hr z,he]

end Bic.Rank
