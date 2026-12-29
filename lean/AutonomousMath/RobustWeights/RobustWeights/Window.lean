import RobustWeights.WindowBasic

/-! # Stability of the integration interval and the individual shares

To compare intervals we translate one integral by exactly the shift in
the pointwise bounds. The only possible excess comes from an initial
piece of length at most twice the shift.
-/

namespace RobustWeights
noncomputable section
open intervalIntegral MeasureTheory

variable {X Y : Type*} [Fintype X] [Fintype Y]
    {d : X → X → ℝ} {e : Y → Y → ℝ} {a B C T U h : ℝ}

private theorem translated {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hc : 0 ≤ C) (hu : C ≤ U) (cmp : ∀ t, 0 ≤ t → f (t + h) ≤ g t) :
    (∫ t in (C+h)..(U+h), f t) ≤ ∫ t in C..U, g t := by
  have hi : IntervalIntegrable (fun t => f (t + h)) volume C U := by
    simpa using (hf (C+h) (U+h)).comp_add_right h
  rw [← integral_comp_add_right]
  exact integral_mono_on hu hi (hg _ _) fun t ht => cmp t (hc.trans ht.1)

private theorem move_bottom [Nonempty X] (u : Window d a B T) (v : Window e a C U)
    (m : Metric d) (p : Metric e) (tops : T ≤ U + h)
    (cmp : ∀ t, 0 ≤ t → mass d (t + h) ≤ mass e t) :
    B ≤ C + h := by
  have upper := translated (mass_int m) (mass_int p) v.bottom v.width.le cmp
  have tail : 0 ≤ ∫ t in T..(U+h), mass d t :=
    integral_nonneg tops (fun t _ => zero_le_one.trans (mass_one m t))
  have join := integral_add_adjacent_intervals (mass_int m (C+h) T) (mass_int m T (U+h))
  apply (mass_strict m T).le_iff_ge.mp
  linarith [u.amount, v.amount]

/-- Interleaving the component counts bounds the change in the lower endpoint. -/
theorem Window.close [Nonempty X] [Nonempty Y] (u : Window d a B T) (v : Window e a C U)
    (m : Metric d) (p : Metric e) (tops : |T - U| ≤ h)
    (de : ∀ t, 0 ≤ t → mass d (t + h) ≤ mass e t)
    (ed : ∀ t, 0 ≤ t → mass e (t + h) ≤ mass d t) : |B - C| ≤ h := by
  rw [abs_sub_le_iff] at tops ⊢
  exact ⟨sub_le_iff_le_add'.mpr (move_bottom u v m p (sub_le_iff_le_add'.mp tops.1) de),
    sub_le_iff_le_add'.mpr (move_bottom v u p m (sub_le_iff_le_add'.mp tops.2) ed)⟩

private theorem prefix_bound (d : X → X → ℝ) (x : X) (b c : ℝ) :
    (∫ t in b..c, part d x t) ≤ max 0 (c - b) := by
  rcases le_total b c with h | h
  · calc
      _ ≤ ∫ _ in b..c, (1:ℝ) :=
        integral_mono_on h (part_int _ _ _ _) intervalIntegrable_const
          fun t _ => part_bound _ _ _
      _ = c - b := by simp
      _ ≤ _ := le_max_right _ _
  · rw [integral_symm]
    exact (neg_nonpos.mpr (integral_nonneg h fun _ _ => (part_pos _ _ _).le)).trans
      (le_max_left _ _)

private theorem move_part (v : Window e a C U) (x : X) (y : Y) (tops : T ≤ U + h)
    (cmp : ∀ t, 0 ≤ t → part d x (t + h) ≤ part e y t) (B : ℝ) :
    (∫ t in B..T, part d x t) - (∫ t in C..U, part e y t) ≤ max 0 (C + h - B) := by
  have upper := translated (part_int d x) (part_int e y) v.bottom v.width.le cmp
  have tail : 0 ≤ ∫ t in T..(U+h), part d x t :=
    integral_nonneg tops (fun t _ => (part_pos _ _ _).le)
  have split := integral_add_adjacent_intervals (part_int d x B (C+h))
    (part_int d x (C+h) (U+h))
  have join := integral_add_adjacent_intervals (part_int d x B T)
    (part_int d x T (U+h))
  linarith [prefix_bound d x B (C+h)]

/-- Individual probabilities in two possibly different finite populations. -/
theorem Window.stable (u : Window d a B T) (v : Window e a C U)
    (m : Metric d) (p : Metric e) (x : X) (y : Y) (tops : |T - U| ≤ h) (nn : 0 ≤ h)
    (de : ∀ t, 0 ≤ t → mass d (t + h) ≤ mass e t)
    (ed : ∀ t, 0 ≤ t → mass e (t + h) ≤ mass d t)
    (xy : ∀ t, 0 ≤ t → part d x (t + h) ≤ part e y t)
    (yx : ∀ t, 0 ≤ t → part e y (t + h) ≤ part d x t) :
    |share d a B T x - share e a C U y| ≤ 2 * h / a := by
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  have bot := u.close v m p tops de ed
  have ha := u.positive m
  unfold share
  rw [← sub_div, abs_div, abs_of_pos ha, div_le_div_iff_of_pos_right ha]
  rw [abs_sub_le_iff] at bot tops ⊢
  constructor
  · refine (move_part v x y (sub_le_iff_le_add'.mp tops.1) xy B).trans ?_
    exact max_le (mul_nonneg (by norm_num) nn) (by linarith)
  · refine (move_part u y x (sub_le_iff_le_add'.mp tops.2) yx C).trans ?_
    exact max_le (mul_nonneg (by norm_num) nn) (by linarith)

/-- A shift by the distance between two labels brings them into a common
component, with only one initial interval lost. -/
theorem Window.fair (u : Window d a B T) (m : Metric d) (x y : X) :
    |share d a B T x - share d a B T y| ≤ d x y / a := by
  let : Nonempty X := ⟨x⟩
  have nn := m.nn x y
  have one (r s : X) (hrs : d r s ≤ d x y) :
      (∫ t in B..T, part d r t) - (∫ t in B..T, part d s t) ≤ d x y := by
    have cmp (t : ℝ) (ht : 0 ≤ t) : part d r (t + d x y) ≤ part d s t := by
      have l : Link d (t + d x y) r s := Link.edge (by linarith)
      have eq : part d r (t + d x y) = part d s (t + d x y) := by
        unfold part
        rw [l.block_eq m]
      rw [eq]
      exact decreasing d s (by linarith)
    refine (move_part u r s (by linarith : T ≤ T + d x y) cmp B).trans ?_
    exact max_le nn (by linarith)
  have ha := u.positive m
  unfold share
  rw [← sub_div, abs_div, abs_of_pos ha, div_le_div_iff_of_pos_right ha, abs_sub_le_iff]
  exact ⟨one x y le_rfl, one y x (m.symm y x).le⟩

end
end RobustWeights
