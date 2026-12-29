import MeanTree.Basic

/-! # Triangle and four-point gaps for finite distances -/

namespace MeanTree
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {d s t : Kernel X} {D : ℝ}

/-- A distance with a given upper bound on the diameter. -/
structure BoundedMetric (d : Kernel X) (D : ℝ) : Prop extends Similar d D where
  diag : ∀ x, d x x = 0
  pos : ∀ {x y}, x ≠ y → 0 < d x y
  tri : ∀ x y z, d x y ≤ d x z + d y z

def IsUltrametric (d : Kernel X) : Prop :=
  ∀ x y z, d x y ≤ max (d x z) (d y z)

/-- Four-point inequality for a tree pseudometric. -/
def FourPoint (d : Kernel X) : Prop :=
  ∀ x y z r, d x y + d z r ≤ max (d x z + d y r) (d x r + d y z)

def productAt (d : Kernel X) (r : X) : Kernel X :=
  fun x y => (d x r + d y r - d x y) / 2

def gap (a b c : ℝ) : ℝ :=
  max (a - max b c) 0 + max (b - max c a) 0 + max (c - max a b) 0

/-- Largest minus second largest, including repetitions. -/
theorem gap_eq (a b c : ℝ) :
    gap a b c = max a (max b c) - max (min a b) (max (min b c) (min c a)) := by
  let med (x y z : ℝ) := max (min x y) (max (min y z) (min z x))
  let diff (x y z : ℝ) := max x (max y z) - med x y z
  have cyc (x y z : ℝ) : diff x y z = diff y z x := by
    unfold diff med
    simp only [max_left_comm, max_comm]
  have turn (x y z) : gap x y z = gap y z x := by unfold gap; ring
  have top (x y z) (h : max y z ≤ x) : gap x y z = diff x y z := by
    obtain ⟨p,q⟩ := max_le_iff.mp h
    unfold diff med gap
    rw [max_eq_left h, min_eq_right p, min_eq_left q, max_eq_right (min_le_right y z),
      max_eq_left (sub_nonneg.mpr h), max_eq_right q, max_eq_left p,
      max_eq_right (sub_nonpos.mpr p), max_eq_right (sub_nonpos.mpr q), add_zero, add_zero]
  change gap a b c = diff a b c
  rcases le_total (max b c) a with h|h
  · exact top _ _ _ h
  rcases le_total c b with u | u
  · rw [max_eq_left u] at h
    rw [turn,cyc]
    exact top _ _ _ (max_le u h)
  rw [max_eq_right u] at h
  rw [turn,cyc,turn b,cyc b]
  exact top _ _ _ (max_le h u)

def triangleGap (d : Kernel X) (x y z : X) : ℝ := gap (d x y) (d y z) (d z x)

def quartetGap (d : Kernel X) (r x y z : X) : ℝ :=
  gap (d x y + d z r) (d y z + d x r) (d z x + d y r) / 2

private theorem shift_defect (a b c h : ℝ) :
    max (min (h - c) (h - b) - (h - a)) 0 = max (a - max b c) 0 := by
  rcases le_total b c with h'|h'
  · rw [max_eq_right h', min_eq_left (by linarith)]
    congr 1
    ring
  rw [max_eq_left h', min_eq_right (by linarith)]
  congr 1
  ring

theorem prod_defect (d : Kernel X) (hd : ∀ x y, d x y = d y x) (r x y z : X) :
    defect (productAt d r) x y z =
    max ((d x y + d z r) - max (d y z + d x r) (d z x + d y r)) 0 / 2 := by
  unfold defect productAt
  rw [hd z x, ← max_div_div_right (by norm_num : (0:ℝ) ≤ 2), zero_div]
  congr 1
  rcases le_total (d y z + d x r) (d x z + d y r) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]
    ring
  rw [max_eq_left h, min_eq_right (by linarith)]
  ring

variable [Fintype X] {w : X → ℝ}

def triMean (w : X → ℝ) (f : X → X → X → ℝ) :=
  ∑ x, w x * ∑ y, w y * ∑ z, w z * f x y z

def U (w : X → ℝ) (d : Kernel X) := triMean w (triangleGap d)

def A (w : X → ℝ) (d : Kernel X) :=
  ∑ r, w r * triMean w (quartetGap d r)

theorem triMean.add (w : X → ℝ) (f g : X → X → X → ℝ) :
    triMean w (fun x y z => f x y z + g x y z) = triMean w f + triMean w g := by
  simp only [triMean, mul_add, sum_add_distrib]

theorem triMean.cycle (w : X → ℝ) (f : X → X → X → ℝ) :
    triMean w (fun x y z => f y z x) = triMean w f := by
  simp only [triMean, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

theorem cyclic_defect (w : X → ℝ) (s : Kernel X) :
    triMean w (fun x y z => defect s x y z + defect s y z x + defect s z x y) =
      3 * Hyp w s := by
  have one := triMean.cycle w (defect s)
  have two := triMean.cycle w (fun x y z => defect s y z x)
  rw [triMean.add, triMean.add, two, one]
  change triMean w (defect s) + _ + _ = 3 * triMean w (defect s)
  ring

theorem triangle_average (hd : ∀ x y, d x y = d y x) (w : X → ℝ) (D : ℝ) :
    U w d = 3 * Hyp w (fun x y => D - d x y) := by
  rw [← cyclic_defect]
  unfold U
  congr 1
  funext x y z
  have e (u v t) : defect (fun x y => D - d x y) u v t =
      max (d u v - max (d v t) (d t u)) 0 := by
    rw [hd t u]
    exact shift_defect _ _ _ _
  rw [e,e,e]
  rfl

theorem quartet_average (hd : ∀ x y, d x y = d y x) (w : X → ℝ) :
    A w d = 3 * ∑ r, w r * Hyp w (productAt d r) := by
  rw [A, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm, ← cyclic_defect]
  congr 2
  funext x y z
  simp only [prod_defect d hd, quartetGap, gap, add_div]

theorem loss_mono (hw : Prob w) {a b c d : Kernel X}
    (h : ∀ x y, |a x y - b x y| ≤ |c x y - d x y|) :
    loss w a b ≤ loss w c d :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (hw.nn y)) (hw.nn x)

theorem best_root (hw : Prob w) (hd : ∀ x y, d x y = d y x) :
    ∃ r, Hyp w (productAt d r) ≤ A w d / 3 := by
  have ne : (univ : Finset X).Nonempty := by
    obtain ⟨x, hx, _⟩ := exists_ne_zero_of_sum_ne_zero (hw.total.trans_ne one_ne_zero)
    exact ⟨x, hx⟩
  obtain ⟨r, _, best⟩ := univ.exists_min_image (fun r => Hyp w (productAt d r)) ne
  refine ⟨r, ?_⟩
  rw [quartet_average hd, mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  calc
    _ = ∑ x, w x * Hyp w (productAt d r) := by rw [← sum_mul, hw.total, one_mul]
    _ ≤ _ := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (best x hx) (hw.nn x)

end
end MeanTree

namespace MeanTree
noncomputable section
open scoped Classical
variable {X : Type} {s t : Kernel X} {b : ℝ}

private theorem quad_aux {a b p q u v ε : ℝ} (h : b ≤ a)
    (x : a ≤ max p v + ε) (y : a ≤ max q u + ε)
    (z : b ≤ max p u + ε) (r : b ≤ max q v + ε) :
    a + b ≤ max (p + q) (u + v) + 2*ε := by
  have l := le_max_left (p + q) (u + v)
  have g := le_max_right (p + q) (u + v)
  rcases le_total v p with x' | x' <;> rcases le_total u q with y' | y'
  · rw [max_eq_left x'] at x
    rw [max_eq_left y'] at y
    linarith
  · rw [max_eq_left x'] at x
    rw [max_eq_right y'] at y
    rcases le_total q v with h' | h'
    · rw [max_eq_right h'] at r
      linarith
    rw [max_eq_left h'] at r
    linarith
  · rw [max_eq_right x'] at x
    rw [max_eq_left y'] at y
    rcases le_total p u with h' | h'
    · rw [max_eq_right h'] at z
      linarith
    rw [max_eq_left h'] at z
    linarith
  rw [max_eq_right x'] at x
  rw [max_eq_right y'] at y
  linarith

theorem quad_bound {a b p q u v ε : ℝ}
    (x : a ≤ max p v + ε) (y : a ≤ max q u + ε)
    (z : b ≤ max p u + ε) (r : b ≤ max q v + ε) :
    a + b ≤ max (p + q) (u + v) + 2*ε := by
  rcases le_total b a with h | h
  · exact quad_aux h x y z r
  rw [add_comm a,add_comm u]
  exact quad_aux h z r x y

/-- A distance satisfying the strong triangle inequality satisfies the
four-point condition, without any assumption on the diagonal or signs. -/
theorem IsUltrametric.four (ht : IsUltrametric t) (hs : ∀ x y, t x y = t y x) :
    FourPoint t := by
  intro x y z r
  have h := quad_bound (a := t x y) (b := t z r) (p := t x z) (q := t y r)
    (u := t x r) (v := t y z) (ε := 0)
    (by simpa using ht x y z) (by rw [max_comm, add_zero]; exact ht x y r)
    (by rw [hs x z, hs x r, add_zero]; exact ht z r x)
    (by rw [hs y r, hs y z, max_comm, add_zero]; exact ht z r y)
  simpa using h

def Dominated (s : Kernel X) : Prop := ∀ x y, s x y ≤ s x x

/-- Preserve prescribed leaf heights in a fitted similarity. -/
def clip (s t : Kernel X) : Kernel X := fun x y =>
  if x = y then s x x else min (min (s x x) (s y y)) (t x y)

theorem clip_diag (s t : Kernel X) (x : X) : clip s t x x = s x x := by simp [clip]

theorem clip_dom (s t : Kernel X) : Dominated (clip s t) := by
  intro x y
  by_cases h : x = y
  · rw [h]
  rw [clip_diag, clip, ite_eq_right h]
  exact (min_le_left _ _).trans (min_le_left _ _)

theorem clip_similar (hs : Similar s b) (ht : Similar t b) :
    Similar (clip s t) b where
  symm x y := by
    by_cases h : x = y
    · rw [h]
    rw [clip, clip, ite_eq_right h, ite_eq_right (Ne.symm h), min_comm (s x x), ht.symm]
  nn x y := by
    unfold clip
    split
    · exact hs.nn _ _
    exact le_min (le_min (hs.nn _ _) (hs.nn _ _)) (ht.nn _ _)
  le x y := (clip_dom s t x y).trans (by rw [clip_diag]; exact hs.le _ _)

theorem clip_ultra (hs : Similar s b) (ht : Similar t b) (u : Ultra t) :
    Ultra (clip s t) := by
  intro x y z
  by_cases h : x = y
  · subst y
    rw [min_self]
    exact clip_dom _ _ _ _
  by_cases xz : x = z
  · subst z
    rw [(clip_similar hs ht).symm y x]
    exact min_le_right _ _
  by_cases yz : y = z
  · subst z
    exact min_le_left _ _
  unfold clip
  rw [ite_eq_right h, ite_eq_right xz, ite_eq_right yz]
  apply le_min
  · apply le_min
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans (u x y z)

theorem clip_error (hs : Similar s b) (dom : Dominated s) (t : Kernel X) (x y : X) :
    |s x y - clip s t x y| ≤ |s x y - t x y| := by
  by_cases h : x = y
  · subst y
    rw [clip_diag, sub_self, abs_zero]
    exact abs_nonneg _
  have low := le_min (dom x y) ((hs.symm x y).le.trans (dom y x))
  rw [clip, ite_eq_right h]
  rcases le_total (min (s x x) (s y y)) (t x y) with l | l
  · rw [min_eq_left l, abs_of_nonpos (sub_nonpos.mpr low),
      abs_of_nonpos (sub_nonpos.mpr (low.trans l))]
    linarith
  rw [min_eq_right l]

variable [Fintype X] {w : X → ℝ}

theorem fit_heights (hw : Prob w) (hs : Similar s b) (dom : Dominated s)
    (fit : ∃ t, Similar t b ∧ Ultra t ∧ loss w s t ≤ 198*Real.sqrt (b*Hyp w s)) :
    ∃ u, Similar u b ∧ Ultra u ∧ Dominated u ∧ (∀ x, u x x = s x x) ∧
      loss w s u ≤ 198*Real.sqrt (b*Hyp w s) := by
  obtain ⟨t, ht, ul, bound⟩ := fit
  exact ⟨clip s t, clip_similar hs ht, clip_ultra hs ht ul, clip_dom _ _, clip_diag _ _,
    (loss_mono hw (clip_error hs dom t)).trans bound⟩

end
end MeanTree
