import RobustWeights.Components

/-! # The first threshold at which a component diameter and the scale sum to the budget -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ} {a T U h : ℝ}

theorem Stop.pos (s : Stop d a T) (m : Metric d) (ha : 0 < a) : 0 < T := by
  obtain ⟨x,y,l,b⟩ := s.1
  by_contra! nt
  have hy : y ∈ {z | d x z = 0} := by
    by_contra ne
    obtain ⟨i,hi,j,hj,c⟩ := l {z | d x z = 0} (m.diag x) ne
    apply hj
    change d x j = 0
    change d x i = 0 at hi
    linarith [m.tri x i j, m.nn x j]
  change d x y = 0 at hy
  linarith

theorem Stop.le (s : Stop d a T) {x y : X} (l : Link d U x y) (b : a ≤ U + d x y) :
    T ≤ U := le_of_not_gt fun lt => (s.2 U lt x y l).not_ge b

theorem Stop.move (s : Stop d a T) (r : Stop e a U) (f : X → Y)
    (err : ∀ x y, |d x y - e (f x) (f y)| ≤ h) : U ≤ T + h := by
  obtain ⟨x,y,l,b⟩ := s.1
  have sub (i j : X) := abs_le.mp (err i j)
  refine r.le (l.map (f := f) ?_) ?_
  · intro i j q
    linarith [(sub i j).1]
  · linarith [(sub x y).2]

theorem exists_stop [Fintype X] [Nonempty X] (m : Metric d) :
    ∃ T, Stop d a T := by
  let R : Finset ℝ := insert 0 (univ.image fun p : X × X => d p.1 p.2)
  let S := R ∪ R.image (fun r => a - r)
  let H (t : ℝ) := ∃ x y, Link d t x y ∧ a ≤ t + d x y
  have edge (i j : X) : d i j ∈ R := mem_insert_of_mem
    (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  have candidate (i j : X) : a - d i j ∈ S :=
    mem_union_right _ (mem_image_of_mem _ (edge i j))
  obtain ⟨z⟩ := ‹Nonempty X›
  have live : (S.filter H).Nonempty := by
    refine ⟨a,mem_filter.mpr ⟨by simpa [m.diag] using candidate z z,
      z,z, Link.self _ _ _,by simp [m.diag]⟩⟩
  let T := (S.filter H).min' live
  refine ⟨T,(mem_filter.mp (min'_mem _ live)).2,?_⟩
  intro t lt i j l
  by_contra! b
  have keep : (S.filter (· ≤ t)).Nonempty := ⟨a - d i j,
    mem_filter.mpr ⟨candidate i j,by linarith⟩⟩
  let u := (S.filter (· ≤ t)).max' keep
  have um : u ∈ S ∧ u ≤ t := mem_filter.mp (max'_mem _ keep)
  have high (r : ℝ) (hr : r ∈ S) (h : r ≤ t) : r ≤ u :=
    le_max' _ _ (mem_filter.mpr ⟨hr,h⟩)
  have hu : Link d u i j :=
    l.map (f := id) fun x y q => high _ (mem_union_left _ (edge x y)) q
  have good : u ∈ S.filter H := mem_filter.mpr ⟨um.1,i,j,hu,by
    linarith [high _ (candidate i j) (by linarith)]⟩
  exact lt.not_ge ((min'_le _ u good).trans um.2)

end
end RobustWeights
