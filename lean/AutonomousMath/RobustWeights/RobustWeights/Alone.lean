import RobustWeights.Locality

/-! # A single insertion at a distant center

If the lower endpoint moves up, compare the total share of all labels
other than the observer. If it moves down, use the original stopping
time to locate the earliest possible change in the observer's component.
-/

namespace RobustWeights.Expansion
noncomputable section
open Finset intervalIntegral
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {a B C T U h t : ℝ} {f : Y → X} {r : X → Y} {y : Y}
    (b : Expansion d e f r y a h)

/-- A pair of distinct labels includes at least one original label. -/
private theorem alone_project (b : Expansion d e f r y a h)
    (sole : ∀ i j, i ≠ f (r i) → j ≠ f (r j) → i = j)
    (i j : X) : |d i j - e (r i) (r j)| ≤ h := by
  have m := b.big
  by_cases hi : i = f (r i)
  · rw [← b.iso, ← hi, abs_le]
    constructor <;> linarith [m.tri i j (f (r j)), m.tri i (f (r j)) j,
      m.symm j (f (r j)), b.close j]
  by_cases hj : j = f (r j)
  · rw [← b.iso, ← hj, abs_le]
    constructor <;> linarith [m.tri (f (r i)) i j, m.tri i (f (r i)) j,
      m.symm i (f (r i)), b.close i]
  rw [sole i j hi hj, m.diag, b.old.diag, sub_zero, abs_zero]
  exact b.nn

variable [Fintype X] [Fintype Y]

private def others (d : X → X → ℝ) (x : X) (t : ℝ) := mass d t - part d x t

private theorem others_int (m : Metric d) (x : X) (l u : ℝ) :
    IntervalIntegrable (others d x) MeasureTheory.volume l u :=
  (mass_int m l u).sub (part_int d x l u)

private theorem others_nn (m : Metric d) (x : X) {l u : ℝ} (le : l ≤ u) :
    0 ≤ ∫ t in l..u, others d x t := by
  let : Nonempty X := ⟨x⟩
  exact integral_nonneg le fun t _ =>
    sub_nonneg.mpr ((part_bound d x t).trans (mass_one m t))

private theorem others_total (m : Metric d) (x : X) (u : Window d a C U) :
    (∫ t in C..U, others d x t) = a - ∫ t in C..U, part d x t := by
  unfold others
  rw [integral_sub (mass_int m _ _) (part_int d x _ _), u.amount]

include b

/-- The original labels can only lose share pointwise. Apart from them,
there is one label with share at most one. -/
private theorem alone_others (z : X) (ne : z ≠ f (r z))
    (sole : ∀ i j, i ≠ f (r i) → j ≠ f (r j) → i = j) (t : ℝ) :
    others d (f y) t ≤ others e y t + 1 := by
  have inj : Function.Injective f := Function.LeftInverse.injective b.keep
  have outside : z ∉ univ.image f := by
    intro hz
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    exact ne (by rw [b.keep])
  have cover : insert z (univ.image f) = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases hi : i = f (r i)
    · exact mem_insert_of_mem (mem_image.mpr ⟨r i, mem_univ _, hi.symm⟩)
    exact mem_insert.mpr (Or.inl (sole i z hi ne))
  have total : mass d t = part d z t + ∑ i, part d (f i) t := by
    unfold mass
    rw [← cover, sum_insert outside, sum_image inj.injOn]
  have cmp : ∑ i ∈ univ.erase y, part d (f i) t ≤ ∑ i ∈ univ.erase y, part e i t :=
    sum_le_sum fun i _ => part_le_map inj b.old_link i
  unfold others
  rw [total, mass]
  linarith only [part_bound d z t, cmp,
    sum_erase_add univ (fun i => part d (f i) t) (mem_univ y),
    sum_erase_add univ (fun i => part e i t) (mem_univ y)]

/-- On a subinterval of the old window, the excess share of the other
labels can accrue only before the new point joins its center. -/
private theorem alone_later (z : X) (ne : z ≠ f (r z))
    (sole : ∀ i j, i ≠ f (r i) → j ≠ f (r j) → i = j)
    (s : Stop d a U) (v : Stop e a T) (u : Window d a C U) (w : Window e a B T)
    (bc : B ≤ C) :
    (∫ t in B..T, part e y t) - (∫ t in C..U, part d (f y) t) ≤ h := by
  have ut := (b.ends s v).1
  let D := min U (max C h)
  have cd : C ≤ D := le_min u.width.le (le_max_left _ _)
  have du : D ≤ U := min_le_left _ _
  have width : D - C ≤ h := by
    have le : D ≤ C + h := (min_le_right _ _).trans
      (max_le (le_add_of_nonneg_right b.nn) (le_add_of_nonneg_left u.bottom))
    linarith
  have start : (∫ t in C..D, others d (f y) t) ≤ ∫ t in C..D, others e y t + 1 :=
    integral_mono_on cd (others_int b.big _ _ _)
      ((others_int b.old _ _ _).add intervalIntegrable_const) fun t _ =>
        b.alone_others z ne sole t
  rw [integral_add (others_int b.old _ _ _) intervalIntegrable_const,
    integral_const, smul_eq_mul, mul_one] at start
  have finish : (∫ t in D..U, others d (f y) t) ≤ ∫ t in D..U, others e y t := by
    apply integral_mono_on_of_le_Ioo du (others_int b.big _ _ _) (others_int b.old _ _ _)
    intro t ht
    have le : h ≤ t := by
      by_contra! bad
      exact ht.1.not_ge (le_min ht.2.le (bad.le.trans (le_max_right _ _)))
    unfold others
    rw [b.unchanged s le ht.2]
    exact sub_le_sub (b.counts le) le_rfl
  have left := others_nn b.old y bc
  have right := others_nn b.old y ut
  have split (l m r : ℝ) := integral_add_adjacent_intervals
    (others_int b.old y l m) (others_int b.old y m r)
  linarith only [width, start, finish, left, right, split B C D, split B D U, split B U T,
    integral_add_adjacent_intervals (others_int b.big (f y) C D) (others_int b.big (f y) D U),
    others_total b.big (f y) u, others_total b.old y w]

private theorem alone_gain (s : Stop d a U) (v : Stop e a T)
    (u : Window d a C U) (w : Window e a B T)
    (proj : ∀ i j, |d i j - e (r i) (r j)| ≤ h) :
    (∫ t in C..U, part d (f y) t) - (∫ t in B..T, part e y t) ≤ h := by
  let : Nonempty X := ⟨f y⟩
  let : Nonempty Y := ⟨y⟩
  have ut := (b.ends s v).1
  have top : |T - U| ≤ h := abs_le.mpr
    ⟨by linarith [b.nn], by linarith [s.move v r proj]⟩
  have bot : |B - C| ≤ h := by
    refine w.close u b.old b.big top ?_ ?_
    · intro t _
      refine mass_le_map b.big b.old (Function.LeftInverse.surjective b.keep) ?_
      intro i j g
      exact g.map fun i j ij => by linarith [(abs_le.mp (proj i j)).1]
    · intro t ht
      exact (b.counts (by linarith : h ≤ t+h)).trans
        (sum_le_sum fun i _ => decreasing e i (by linarith [b.nn] : t ≤ t+h))
  have cmp : (∫ t in C..U, part d (f y) t) ≤ ∫ t in C..U, part e y t :=
    integral_mono_on u.width.le (part_int _ _ _ _) (part_int _ _ _ _) fun _ _ =>
      part_le_map (Function.LeftInverse.injective b.keep) b.old_link y
  have tail := part_area e y ut
  have join := integral_add_adjacent_intervals (part_int e y C U) (part_int e y U T)
  rcases le_total C B with p|p
  · linarith only [cmp, tail, join, part_length e y p, (abs_le.mp bot).2,
      integral_add_adjacent_intervals (part_int e y C B) (part_int e y B T)]
  · linarith only [cmp, tail, join, part_area e y p, b.nn,
      integral_add_adjacent_intervals (part_int e y B C) (part_int e y C T)]

/-- Before the last interval of length h, any path from the observer to
the new label would project to an old path reaching the distant center. -/
private theorem alone_earlier (s : Stop d a U) (v : Stop e a T)
    (u : Window d a C U) (w : Window e a B T)
    (proj : ∀ i j, |d i j - e (r i) (r j)| ≤ h) (cb : C ≤ B) :
    (∫ t in B..T, part e y t) - (∫ t in C..U, part d (f y) t) ≤ h := by
  rcases le_total (T-h) B with short|bd
  · linarith only [short, part_length e y w.width.le, part_area d (f y) u.width.le]
  have du : T - h ≤ U := by linarith only [s.move v r proj]
  have cmp : (∫ t in B..(T-h), part e y t) ≤ ∫ t in B..(T-h), part d (f y) t := by
    apply integral_mono_on_of_le_Ioo bd (part_int _ _ _ _) (part_int _ _ _ _)
    intro t ht
    refine (b.clean ?_).ge
    intro i link
    by_contra ne
    have reach : Link e (t+h) (r (f y)) (r i) :=
      link.map fun j k jk => by linarith only [jk, (abs_le.mp (proj j k)).1]
    rw [b.keep] at reach
    have past := v.le reach (by linarith only [w.bottom, ht.1, b.nn, b.far i ne])
    linarith only [past, ht.2]
  linarith only [cmp, part_length e y (sub_le_self T b.nn), part_area d (f y) cb,
    part_area d (f y) du,
    integral_add_adjacent_intervals (part_int e y B (T-h)) (part_int e y (T-h) T),
    integral_add_adjacent_intervals (part_int d (f y) C B) (part_int d (f y) B (T-h)),
    integral_add_adjacent_intervals (part_int d (f y) C (T-h)) (part_int d (f y) (T-h) U)]

/-- A single insertion changes a distant observer's probability by at most h/a. -/
theorem singleton (ha : 0 < a) (z : X) (ne : z ≠ f (r z))
    (sole : ∀ i j, i ≠ f (r i) → j ≠ f (r j) → i = j) :
    |weight d a (f y) - weight e a y| ≤ h/a := by
  let : Nonempty X := ⟨f y⟩
  let : Nonempty Y := ⟨y⟩
  let u := plan b.big ha
  let v := plan b.old ha
  rw [formula b.big ha, formula b.old ha, share, share, ← sub_div, abs_div, abs_of_pos ha,
    div_le_div_iff_of_pos_right ha, abs_sub_le_iff]
  have proj := b.alone_project sole
  refine ⟨b.alone_gain u.stop v.stop u.win v.win proj, ?_⟩
  rcases le_total u.B v.B with early | late
  · exact b.alone_earlier u.stop v.stop u.win v.win proj early
  exact b.alone_later z ne sole u.stop v.stop u.win v.win late

end
end RobustWeights.Expansion
