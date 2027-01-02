import Bic.RoughBoundary

/-! # From consistent conical geodesic bicombings to stopped paths -/
noncomputable section
open Set
namespace Bic.Rank

variable {X : Type*} [MetricSpace X]

/-- Geodesicity, conicality and consistency on oriented subintervals.
No symmetry under reversing a segment is required. -/
structure Comb (X : Type*) [MetricSpace X] where
  σ : X → X → ℝ → X
  start : ∀ x y, σ x y 0 = x
  finish : ∀ x y, σ x y 1 = y
  speed : ∀ x y s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
    dist (σ x y s) (σ x y t) = |s-t| * dist x y
  cone : ∀ x y a b t, t ∈ Icc (0:ℝ) 1 →
    dist (σ x y t) (σ a b t) ≤ (1-t)*dist x a + t*dist y b
  consistent : ∀ x y s t r, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → s ≤ t →
    r ∈ Icc (0:ℝ) 1 → σ (σ x y s) (σ x y t) r = σ x y ((1-r)*s+r*t)

namespace Comb
variable (A : Comb X) (o x : X) {s t : ℝ}

lemma const (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : A.σ o o t = o := by
  have h := A.speed o o t 0 ht ⟨le_rfl,zero_le_one⟩
  rw [A.start,dist_self,mul_zero] at h
  exact dist_eq_zero.mp h

def stopped (t : ℝ) : X := if t ≤ 0 then o else
  if dist o x ≤ t then x else A.σ o x (t / dist o x)

lemma at_start (ht : t ≤ 0) : A.stopped o x t = o := by simp [stopped,ht]

lemma at_end (ht : dist o x ≤ t) : A.stopped o x t = x := by
  unfold stopped
  split_ifs with h
  · exact dist_eq_zero.mp (le_antisymm (ht.trans h) dist_nonneg)
  · rfl

private lemma ratio {R : ℝ} (ht : 0 ≤ t) (hr : t ≤ R) : t/R ∈ Icc (0:ℝ) 1 := by
  rcases eq_or_lt_of_le (ht.trans hr) with h|h
  · simp [← h]
  · exact ⟨div_nonneg ht h.le,(div_le_one h).mpr hr⟩

lemma before (ht : 0 ≤ t) (hr : t ≤ dist o x) :
    A.stopped o x t = A.σ o x (t / dist o x) := by
  rcases eq_or_lt_of_le ht with h|h
  · rw [← h,A.at_start _ _ le_rfl,zero_div,A.start]
  rcases eq_or_lt_of_le hr with h'|h'
  · rw [← h',div_self h.ne',A.finish,A.at_end _ _ h'.ge]
  simp [stopped,not_le.mpr h,not_le.mpr h']

lemma location (ht : 0 ≤ t) (hr : t ≤ dist o x) : dist o (A.stopped o x t) = t := by
  rw [A.before o x ht hr]
  have h := A.speed o x 0 _ ⟨le_rfl,zero_le_one⟩ (ratio ht hr)
  rw [A.start,zero_sub,abs_neg,abs_of_nonneg (ratio ht hr).1] at h
  rw [h]
  rcases eq_or_lt_of_le (ht.trans hr) with he|he
  · rw [← he,mul_zero]; linarith
  · exact div_mul_cancel₀ _ he.ne'

lemma nest (hst : t ≤ s) : A.stopped o (A.stopped o x s) t = A.stopped o x t := by
  rcases le_or_gt t 0 with ht|ht
  · rw [A.at_start _ _ ht,A.at_start _ _ ht]
  rcases le_or_gt (dist o x) s with hs|hs
  · rw [A.at_end _ _ hs]
  have hp := ht.trans_le hst
  have h₁ := A.location o x hp.le hs.le
  rw [A.before o _ ht.le (hst.trans_eq h₁.symm),h₁,A.before o x hp.le hs.le,
    A.before o x ht.le (hst.trans hs.le)]
  have h := A.consistent o x 0 _ _ ⟨le_rfl,zero_le_one⟩ (ratio hp.le hs.le)
    (ratio hp.le hs.le).1 (ratio ht.le hst)
  rw [A.start,mul_zero,zero_add,show t/s*(s/dist o x) = t/dist o x by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hp.ne']] at h
  exact h

lemma straight : TestPath (A.stopped o x) (dist o x) where
  speed s hs t ht := by
    rw [A.before o x hs.1 hs.2,A.before o x ht.1 ht.2,
      A.speed _ _ _ _ (ratio hs.1 hs.2) (ratio ht.1 ht.2),← sub_div,abs_div,abs_of_nonneg dist_nonneg]
    rcases eq_or_lt_of_le (dist_nonneg (x := o) (y := x)) with h|h
    · rw [← h,mul_zero]; exact abs_nonneg _
    · exact (div_mul_cancel₀ _ h.ne').le
  mid u r hu hv hr z := by
    have hl : u-r ∈ Icc 0 (dist o x) := ⟨hu,by linarith⟩
    have hh : u+r ∈ Icc 0 (dist o x) := ⟨by linarith,hv⟩
    have hm : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    have he := A.consistent o x _ _ _ (ratio hl.1 hl.2) (ratio hh.1 hh.2)
      (div_le_div_of_nonneg_right (by linarith) dist_nonneg) hm
    rw [show (1-1/2)*((u-r)/dist o x)+(1/2)*((u+r)/dist o x) = u/dist o x by ring] at he
    rw [A.before o x (by linarith : 0 ≤ u) (by linarith),← he,
      A.before o x hl.1 hl.2,A.before o x hh.1 hh.2]
    have h := A.cone (A.σ o x ((u-r)/dist o x)) (A.σ o x ((u+r)/dist o x)) z z _ hm
    rw [A.const _ _ hm] at h
    linarith only [h]

def radial : Radial X o where
  path := A.stopped o
  start _ _ := A.at_start _ _
  stop _ _ := A.at_end _ _
  test := A.straight o
  nested _ _ _ := A.nest _ _
  contract x y R t hx hy ht hr := by
    rw [A.before o _ ht (hr.trans_eq hx.symm),A.before o _ ht (hr.trans_eq hy.symm),hx,hy]
    rcases eq_or_lt_of_le (ht.trans hr) with h|h
    · rw [← h,zero_mul]; positivity
    have hc := A.cone o x o y _ (ratio ht hr)
    rw [dist_self,mul_zero,zero_add] at hc
    apply (mul_le_mul_of_nonneg_left hc h.le).trans_eq
    rw [← mul_assoc,mul_div_cancel₀ _ h.ne']

end Comb
end Bic.Rank
