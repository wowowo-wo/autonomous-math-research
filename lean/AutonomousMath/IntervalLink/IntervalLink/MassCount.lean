import IntervalLink.MassGrowth

/-!
# The number of charged pairs at one scale

For each direction at a fixed endpoint, the score intervals corresponding
to charges have disjoint interiors. Their total length fits between two
bounds on the score. The first charge pays for the additive terms.
-/

open Finset Real
namespace IntervalLink.Mass

variable {V : Type*}

private theorem packing (f g : V → ℝ) (a b : ℝ) (S : Finset V) (ab : a ≤ b)
    (lo : ∀ y ∈ S, a ≤ f y) (hi : ∀ y ∈ S, g y ≤ b)
    (gap : ∀ y ∈ S, f y + 31 / 100 ≤ g y)
    (sep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → g y ≤ f z ∨ g z ≤ f y) :
    a + S.card * (31 / 100 : ℝ) ≤ b := by
  classical
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simpa using ab
    obtain ⟨z, hz, best⟩ := S.exists_max_image g ne
    have upper (y) (hy : y ∈ S.erase z) : g y ≤ f z := by
      obtain ⟨n, ys⟩ := mem_erase.mp hy
      rcases sep y ys z hz n with good | bad
      · exact good
      · linarith only [bad, gap y ys, best y ys]
    have prev := ih (S.erase z) (erase_ssubset hz) (f z) (lo z hz)
      (fun y hy => lo y (mem_of_mem_erase hy)) upper
      (fun y hy => gap y (mem_of_mem_erase hy))
      (fun y hy w hw => sep y (mem_of_mem_erase hy) w (mem_of_mem_erase hw))
    rw [← card_erase_add_one hz, Nat.cast_add, Nat.cast_one]
    linarith only [prev, gap z hz, hi z hz]

variable [LinearOrder V] {x y z : V}

theorem span_of_le (h : x ≤ y) : span x y = Set.Icc x y := by
  rw [span, min_eq_left h, max_eq_right h]

private theorem nest_right (xy : x < y) (yz : y < z) : span x y ⊆ prior x z := by
  intro w hw
  rw [span_of_le xy.le] at hw
  exact ⟨by rw [span_of_le (xy.trans yz).le]; exact ⟨hw.1, hw.2.trans yz.le⟩,
    (hw.2.trans_lt yz).ne⟩

private theorem nest_left (zy : z < y) (yx : y < x) : span x y ⊆ prior x z := by
  intro w hw
  rw [span_swap y x, span_of_le yx.le] at hw
  refine ⟨?_, (zy.trans_le hw.1).ne'⟩
  rw [span_swap z x, span_of_le (zy.trans yx).le]
  exact ⟨zy.le.trans hw.1, hw.2⟩

variable [Fintype V] {d : V → V → ℝ} {t R : ℝ}

private theorem side_bound (hd : Metric d) (ht : 0 < t) (hr : t / 10 ≤ R)
    (far : log (100 * Fintype.card V) * t ≤ R) (x : V) (S : Finset V)
    (side : (∀ y ∈ S, x < y) ∨ (∀ y ∈ S, y < x)) (paid : ∀ y ∈ S, Paid d t x y) :
    (S.card : ℝ) ≤ 5 * (log (size d x R) - log (size d x (t / 10))) := by
  have small : 0 ≤ t / 10 := by positivity
  have mono := log_size_mono hd small hr x
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simpa only [card_empty, Nat.cast_zero] using
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (sub_nonneg.mpr mono))
  have before (y) (hy : y ∈ S) : x ∈ prior x y := by
    rcases side with l | r
    · exact prior_self (l y hy).ne
    · exact prior_self (r y hy).ne'
  have nest (y) (hy : y ∈ S) (z) (hz : z ∈ S) (h : y ≠ z) :
      span x y ⊆ prior x z ∨ span x z ⊆ prior x y := by
    rcases side with l | r <;> rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (nest_right (l y hy) h)
    · exact Or.inr (nest_right (l z hz) h)
    · exact Or.inr (nest_left h (r z hz))
    · exact Or.inl (nest_left h (r y hy))
  have total := packing (fun y => score d t (prior x y) x) (fun y => score d t (span x y) x)
    (log (size d x (t / 10)) - 1 / 10) (log (size d x R) + 1 / 100) S
    (by linarith only [mono]) (fun y hy => score_lower hd ht (before y hy))
    (fun y _ => score_upper hd ht (span_left x y) (small.trans hr) far)
    paid (fun y hy z hz h => (nest y hy z hz h).imp
      (score_mono hd ht (span_left x y)) (score_mono hd ht (span_left x z)))
  have pos : 1 ≤ (S.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  linarith only [pos, total]

noncomputable def right (d : V → V → ℝ) (t : ℝ) (x : V) : Finset V := by
  classical
  exact univ.filter (fun y => x < y ∧ Paid d t x y)

noncomputable def left (d : V → V → ℝ) (t : ℝ) (x : V) : Finset V := by
  classical
  exact univ.filter (fun y => y < x ∧ Paid d t x y)

noncomputable def star (d : V → V → ℝ) (t : ℝ) (x : V) : Finset (V × V) :=
  ((right d t x).image fun y => (x, y)) ∪ ((left d t x).image fun y => (y, x))

/-- Keep only pairs in the current length band that earn a charge.
The band is wide enough for every stretch at most two. -/
noncomputable def layer (d : V → V → ℝ) (t : ℝ) : Finset (V × V) :=
  (univ.biUnion (star d t)).filter fun e => d e.1 e.2 ≤ t ∧ t < 2 * d e.1 e.2

theorem mem_layer (xy : x < y) (he : d x y ≤ t) (hb : t < 2 * d x y)
    (paid : Paid d t x y ∨ Paid d t y x) : (x, y) ∈ layer d t := by
  classical
  refine mem_filter.mpr ⟨mem_biUnion.mpr ?_, he, hb⟩
  rcases paid with h | h
  · exact ⟨x, mem_univ _, mem_union.mpr (Or.inl
      (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ y, xy, h⟩, rfl⟩))⟩
  · exact ⟨y, mem_univ _, mem_union.mpr (Or.inr
      (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, xy, h⟩, rfl⟩))⟩

theorem layer_bound (hd : Metric d) (ht : 0 < t) (hr : t / 10 ≤ R)
    (far : log (100 * Fintype.card V) * t ≤ R) :
    ((layer d t).card : ℝ) ≤ 10 * ∑ x : V, (log (size d x R) - log (size d x (t / 10))) := by
  classical
  have bound : (layer d t).card ≤ ∑ x : V, (star d t x).card :=
    (card_le_card (filter_subset _ _)).trans card_biUnion_le
  refine (Nat.cast_le.mpr bound).trans ?_
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have r := side_bound hd ht hr far x (right d t x)
    (Or.inl fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have l := side_bound hd ht hr far x (left d t x)
    (Or.inr fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have union : (star d t x).card ≤ (right d t x).card + (left d t x).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine (Nat.cast_le.mpr union).trans ?_
  rw [Nat.cast_add]
  linarith only [r, l]

end IntervalLink.Mass
