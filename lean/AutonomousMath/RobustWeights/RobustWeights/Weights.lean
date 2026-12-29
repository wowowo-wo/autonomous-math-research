import RobustWeights.Capacity
import RobustWeights.Window
import RobustWeights.Stop
import RobustWeights.Compare

/-! # The rule on finite pseudometric spaces -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : X → X → ℝ} {e : Y → Y → ℝ}
  {a h : ℝ}

structure Schedule (d : X → X → ℝ) (a : ℝ) where
  T : ℝ
  B : ℝ
  stop : Stop d a T
  win : Window d a B T

theorem schedule_exists [Nonempty X] (m : Metric d) (ha : 0 < a) : Nonempty (Schedule d a) := by
  obtain ⟨T,s⟩ := exists_stop m
  have nn := (s.pos m ha).le
  obtain ⟨B,u⟩ := exists_window m nn (capacity m nn s) ha
  exact ⟨T,B,s,u⟩

def plan [Nonempty X] (m : Metric d) (ha : 0 < a) :=
  Classical.choice (schedule_exists m ha)

def weight (d : X → X → ℝ) (a : ℝ) (x : X) : ℝ :=
  let : Nonempty X := ⟨x⟩
  if t : Metric d ∧ 0 < a then
    share d a (plan t.1 t.2).B (plan t.1 t.2).T x
  else 0

theorem formula [Nonempty X] (m : Metric d) (ha : 0 < a) (x : X) :
    weight d a x = share d a (plan m ha).B (plan m ha).T x := by
  unfold weight
  exact dite_eq_left ⟨m,ha⟩

theorem positive (m : Metric d) (ha : 0 < a) (x : X) : 0 < weight d a x := by
  let : Nonempty X := ⟨x⟩
  rw [formula m ha]
  exact (plan m ha).win.share_pos m x

theorem normalized [Nonempty X] (m : Metric d) (ha : 0 < a) :
    ∑ x, weight d a x = 1 := by
  simp_rw [formula m ha]
  exact (plan m ha).win.sum m

theorem fair (m : Metric d) (ha : 0 < a) (x y : X) :
    |weight d a x - weight d a y| ≤ d x y / a := by
  let : Nonempty X := ⟨x⟩
  rw [formula m ha,formula m ha]
  exact (plan m ha).win.fair m x y

theorem change (m : Metric d) (p : Metric e) (ha : 0 < a) (f : X ≃ Y)
    (err : ∀ x y, |d x y - e (f x) (f y)| ≤ h) (x : X) :
    |weight d a x - weight e a (f x)| ≤ 2*h/a := by
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨f x⟩
  let u := plan m ha
  let v := plan p ha
  have back (y z : Y) : |e y z - d (f.symm y) (f.symm z)| ≤ h := by
    rw [abs_sub_comm]
    simpa using err (f.symm y) (f.symm z)
  have de (t : ℝ) (i j : X) (l : Link d t i j) : Link e (t+h) (f i) (f j) :=
    l.map fun r s q => by linarith [(abs_le.mp (err r s)).1]
  have ed (t : ℝ) (i j : Y) (l : Link e t i j) : Link d (t+h) (f.symm i) (f.symm j) :=
    l.map fun r s q => by linarith [(abs_le.mp (back r s)).1]
  rw [formula m ha,formula p ha]
  refine u.win.stable v.win m p x _ ?_ ((abs_nonneg _).trans (err x x))
    (fun t _ => mass_le_map p m f.symm.surjective (ed t))
    (fun t _ => mass_le_map m p f.surjective (de t)) ?_
    (fun t _ => part_le_map f.injective (de t) x)
  · exact abs_sub_le_iff.mpr ⟨by linarith [v.stop.move u.stop f.symm back],
      by linarith [u.stop.move v.stop f err]⟩
  · intro t _
    simpa using part_le_map f.symm.injective (ed t) (f x)

theorem isometry (m : Metric d) (p : Metric e) (ha : 0 < a) (f : X ≃ Y)
    (iso : ∀ x y, e (f x) (f y) = d x y) (x : X) :
    weight e a (f x) = weight d a x := by
  have H := change m p ha f (h := 0) (fun i j => by simp [iso]) x
  symm
  simpa [sub_eq_zero] using H

end
end RobustWeights
