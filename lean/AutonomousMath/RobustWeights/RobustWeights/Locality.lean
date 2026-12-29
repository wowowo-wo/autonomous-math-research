import RobustWeights.Loss

/-! # Uniform locality for insertions at one or more centers -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {a B C T U h t : ℝ} {f : Y → X} {r : X → Y} {y : Y}
open intervalIntegral
namespace Expansion
variable [Fintype X] [Fintype Y] (b : Expansion d e f r y a h)
include b

theorem single_loss (s : Stop d a U) (v : Stop e a T) (u : Window d a C U)
    (w : Window e a B T) (same : ∀ i j, i ≠ f (r i) → j ≠ f (r j) → r i = r j) :
    (∫ t in B..T, part e y t) - (∫ t in C..U, part d (f y) t) ≤ 2*h := by
  have q := b.loss s v u w
  by_cases le : T ≤ U+h
  · exact q.trans (by rcases le_total B h with a|a
                      · rw [max_eq_right a]; linarith [w.bottom]
                      · rw [max_eq_left a]; linarith [b.nn])
  have late := (b.one_center s v same).resolve_left le
  have new : ∃ i, i ≠ f (r i) := by
    by_contra! old
    have dist (i j : X) : |d i j - e (r i) (r j)| ≤ 0 := by
      rw [← b.iso,← old i,← old j,sub_self,abs_zero]
    exact le (by linarith [s.move v r dist,b.nn])
  obtain ⟨i,ne⟩ := new
  have w2 := b.width v w (r i) (b.far i ne)
  rcases le_total a (4*h) with small|large
  · linarith [part_length e y w.width.le,part_area d (f y) u.width.le]
  rw [max_eq_left (show h ≤ B by linarith)] at q
  linarith [(b.ends s v).2]

theorem many (ha : 0 < a) :
    |weight d a (f y) - weight e a y| ≤ 3*h/a := by
  let : Nonempty X := ⟨f y⟩
  let : Nonempty Y := ⟨y⟩
  let u := plan b.big ha
  let v := plan b.old ha
  rw [formula b.big ha,formula b.old ha,share,share,← sub_div,abs_div,abs_of_pos ha,
    div_le_div_iff_of_pos_right ha,abs_sub_le_iff]
  constructor
  · exact (b.gain u.stop v.stop u.win v.win).trans (by linarith [b.nn])
  · refine (b.loss u.stop v.stop u.win v.win).trans ?_
    have end_le := (b.ends u.stop v.stop).2
    rcases le_total v.B h with p|p
    · rw [max_eq_right p]; linarith [v.win.bottom]
    · rw [max_eq_left p]; linarith [b.nn]

theorem single (ha : 0 < a) (same : ∀ i j, i ≠ f (r i) → j ≠ f (r j) → r i = r j) :
    |weight d a (f y) - weight e a y| ≤ 2*h/a := by
  let : Nonempty X := ⟨f y⟩
  let : Nonempty Y := ⟨y⟩
  let u := plan b.big ha
  let v := plan b.old ha
  rw [formula b.big ha,formula b.old ha,share,share,← sub_div,abs_div,abs_of_pos ha,
    div_le_div_iff_of_pos_right ha,abs_sub_le_iff]
  exact ⟨b.gain u.stop v.stop u.win v.win,b.single_loss u.stop v.stop u.win v.win same⟩
end Expansion

end
end RobustWeights
