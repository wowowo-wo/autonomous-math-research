import Bic.Lift

/-! # Rectangles with one bounded side, with the area of the symmetric difference -/
noncomputable section
open Set
namespace Bic

structure Rect where
  w : ℝ
  h : ℝ
  hw : 0 ≤ w
  hh : h ∈ I

namespace Rect

def o : Rect := ⟨0,0,le_rfl,zeroI⟩
instance : Nonempty Rect := ⟨o⟩

def area (x : Rect) := x.w*x.h
def overlap (x y : Rect) := min x.w y.w * min x.h y.h
def gauge (x y : Rect) := area x + area y - 2 * overlap x y

theorem gauge_self (x : Rect) : gauge x x = 0 := by
  simp only [gauge,overlap,area,min_self]
  ring

theorem gauge_comm (x y : Rect) : gauge x y = gauge y x := by
  unfold gauge overlap
  rw [min_comm x.w,min_comm x.h,add_comm]

theorem gauge_o (x : Rect) : gauge x o = area x := by
  simp [gauge,overlap,area,o,min_eq_right x.hw,min_eq_right x.hh.1]

theorem gauge_tri (x y z : Rect) : gauge x z ≤ gauge x y + gauge y z := by
  let a := min x.w y.w
  let b := min x.h y.h
  let c := min y.w z.w
  let d := min y.h z.h
  have ha : a ≤ y.w := min_le_right _ _
  have hb : b ≤ y.h := min_le_right _ _
  have hc : c ≤ y.w := min_le_left _ _
  have hd : d ≤ y.h := min_le_left _ _
  have hu : max a c * max b d ≤ area y := mul_le_mul
    (max_le ha hc) (max_le hb hd) ((le_min x.hh.1 y.hh.1).trans (le_max_left _ _)) y.hw
  have hl : min a c * min b d ≤ overlap x z := by
    apply mul_le_mul
    · exact le_min ((min_le_left a c).trans (min_le_left _ _))
        ((min_le_right a c).trans (min_le_right _ _))
    · exact le_min ((min_le_left b d).trans (min_le_left _ _))
        ((min_le_right b d).trans (min_le_right _ _))
    · exact le_min (le_min x.hh.1 y.hh.1) (le_min y.hh.1 z.hh.1)
    · exact le_min x.hw z.hw
  have hv : overlap x y + overlap y z ≤ min a c * min b d + max a c * max b d := by
    change a*b+c*d ≤ _
    rcases le_total a c with h | h <;> rcases le_total b d with k | k
    · rw [min_eq_left h,min_eq_left k,max_eq_right h,max_eq_right k]
    · rw [min_eq_left h,min_eq_right k,max_eq_right h,max_eq_left k]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
    · rw [min_eq_right h,min_eq_left k,max_eq_left h,max_eq_right k]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
    · rw [min_eq_right h,min_eq_right k,max_eq_left h,max_eq_left k,add_comm]
  unfold gauge
  linarith only [hu,hl,hv]

open scoped Classical
def shrink (vert : Bool) (x : Rect) (t : ℝ) : Rect :=
  if ht : t ∈ I then
    if vert then ⟨x.w,t*x.h,x.hw,mul_nonneg ht.1 x.hh.1,
      (mul_le_of_le_one_left x.hh.1 ht.2).trans x.hh.2⟩
    else ⟨t*x.w,x.h,mul_nonneg ht.1 x.hw,x.hh⟩
  else o

theorem shrink_area (e : Bool) (x : Rect) {t : ℝ} (ht : t ∈ I) :
    area (shrink e x t) = t * area x := by
  cases e <;> simp [area,shrink,ht] <;> ring

theorem shrink_one (e : Bool) (x : Rect) : shrink e x 1 = x := by
  cases e <;> simp [shrink]

theorem overlap_thin (x y : Rect) {t : ℝ} (ht : t ∈ I) :
    overlap x (shrink true y t) ≤ t * x.w := by
  simp only [overlap,shrink,dite_eq_left ht,ite_true]
  rw [mul_comm t x.w]
  exact mul_le_mul (min_le_left _ _) ((min_le_right _ _).trans
    (mul_le_of_le_one_right ht.1 y.hh.2)) (le_min x.hh.1 (mul_nonneg ht.1 y.hh.1)) x.hw

private theorem min_mix (a b u v x y : ℝ) {t : ℝ} (ht : t ∈ I) :
    mix (min (a*x) (u*y)) (min (b*x) (v*y)) t ≤ min (mix a b t*x) (mix u v t*y) := by
  apply le_min
  · exact (mix_mono ht (min_le_left _ _) (min_le_left _ _)).trans
      (le_of_eq (by unfold mix; ring))
  · exact (mix_mono ht (min_le_right _ _) (min_le_right _ _)).trans
      (le_of_eq (by unfold mix; ring))

theorem overlap_mix (e : Bool) (x y : Rect) {a b u v t : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hu : u ∈ I) (hv : v ∈ I) (ht : t ∈ I) :
    mix (overlap (shrink e x a) (shrink e y u)) (overlap (shrink e x b) (shrink e y v)) t ≤
    overlap (shrink e x (mix a b t)) (shrink e y (mix u v t)) := by
  cases e <;> simp [overlap,shrink,ha,hb,hu,hv,mix_mem ha hb ht,mix_mem hu hv ht]
  · exact le_trans (le_of_eq (by unfold mix; ring))
      (mul_le_mul_of_nonneg_right (min_mix a b u v x.w y.w ht) (le_min x.hh.1 y.hh.1))
  · exact le_trans (le_of_eq (by unfold mix; ring))
      (mul_le_mul_of_nonneg_left (min_mix a b u v x.h y.h ht) (le_min x.hw y.hw))

variable {X : Type*} [MetricSpace X] {i : Rect → X}

def Model (i : Rect → X) : Prop := ∀ a b, dist (i a) (i b) = gauge a b

theorem Model.joint (hi : Model i) (e : Bool) (x y : Rect) :
    Joint (i ∘ shrink e x) (i ∘ shrink e y) := by
  intro a ha b hb u hu v hv t ht
  simp only [Function.comp_apply,hi _ _,gauge,shrink_area e _ (mix_mem ha hb ht),
    shrink_area e _ (mix_mem hu hv ht),shrink_area e _ ha,shrink_area e _ hb,
    shrink_area e _ hu,shrink_area e _ hv]
  have hh := overlap_mix e x y ha hb hu hv ht
  unfold mix at *
  linarith only [hh]

theorem Model.radial (hi : Model i) (x : Rect) : dist (i x) (i o) = area x := by
  rw [hi _ _, gauge_o]

theorem Model.start (hi : Model i) (e : Bool) (x : Rect) : i (shrink e x 0) = i o := by
  apply dist_eq_zero.mp
  rw [hi.radial,shrink_area e x zeroI,zero_mul]

end Rect
end Bic
