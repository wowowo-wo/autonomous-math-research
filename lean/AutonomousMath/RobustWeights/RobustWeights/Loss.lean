import RobustWeights.Range

/-! # Loss and gain of a remote label -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {a B C T U h t : ℝ} {f : Y → X} {r : X → Y} {y : Y}

open intervalIntegral
variable [Fintype X] [Fintype Y]

theorem part_length (d : X → X → ℝ) (x : X) {l u : ℝ} (le : l ≤ u) :
    (∫ t in l..u, part d x t) ≤ u-l := by
  calc
    _ ≤ ∫ _ in l..u, (1:ℝ) :=
      integral_mono_on le (part_int _ _ _ _) intervalIntegrable_const fun _ _ => part_bound _ _ _
    _ = _ := by simp

theorem part_area (d : X → X → ℝ) (x : X) {l u : ℝ} (le : l ≤ u) :
    0 ≤ ∫ t in l..u, part d x t :=
  integral_nonneg le fun _ _ => (part_pos _ _ _).le

namespace Expansion
variable (b : Expansion d e f r y a h)
include b

theorem gain (s : Stop d a U) (v : Stop e a T) (u : Window d a C U)
    (w : Window e a B T) :
    (∫ t in C..U, part d (f y) t) - (∫ t in B..T, part e y t) ≤ 2*h := by
  have le : (∫ t in C..U, part d (f y) t) ≤ ∫ t in C..U, part e y t :=
    integral_mono_on u.width.le (part_int _ _ _ _) (part_int _ _ _ _)
      fun _ _ => part_le_map (Function.LeftInverse.injective b.keep) b.old_link y
  have tail := part_area e y (b.ends s v).1
  have j := integral_add_adjacent_intervals (part_int e y C U) (part_int e y U T)
  rcases le_total C B with p|p
  · linarith [part_length e y p,b.lower s v u w,
      integral_add_adjacent_intervals (part_int e y C B) (part_int e y B T)]
  · linarith [part_area e y p,b.nn,
      integral_add_adjacent_intervals (part_int e y B C) (part_int e y C T)]

theorem loss (s : Stop d a U) (v : Stop e a T) (u : Window d a C U)
    (w : Window e a B T) :
    (∫ t in B..T, part e y t) - (∫ t in C..U, part d (f y) t) ≤ max B h-B + (T-U) := by
  let D := max B h
  obtain ⟨q,_⟩ := b.ends s v
  have cd : C ≤ D := b.upper s v u w
  have bd : B ≤ D := le_max_left _ _
  change _ ≤ D-B + (T-U)
  rcases le_total U D with p|p
  · linarith [part_length e y w.width.le,part_area d (f y) u.width.le]
  have eq : (∫ t in D..U, part e y t) ≤ ∫ t in D..U, part d (f y) t :=
    integral_mono_on_of_le_Ioo p (part_int _ _ _ _) (part_int _ _ _ _)
      fun _ ht => (b.unchanged s ((le_max_right _ _).trans ht.1.le) ht.2).ge
  linarith [part_length e y bd,part_length e y q,part_area d (f y) cd,
    integral_add_adjacent_intervals (part_int e y B D) (part_int e y D U),
    integral_add_adjacent_intervals (part_int e y B U) (part_int e y U T),
    integral_add_adjacent_intervals (part_int d (f y) C D) (part_int d (f y) D U)]

omit [Fintype X] in
theorem width (v : Stop e a T) (w : Window e a B T) (i : Y) (far : a ≤ e y i) :
    2*(T - B) ≤ a := by
  let : Nonempty Y := ⟨y⟩
  have ne : y ≠ i := by
    rintro rfl
    rw [b.old.diag] at far
    exact (w.positive b.old).not_ge far
  have two (t : ℝ) (ht : t ∈ Set.Ioo B T) : 2 ≤ mass e t := by
    have no (l : Link e t y i) : False := by linarith [v.2 t ht.2 y i l,ht.1,w.bottom]
    have sep : ∀ z ∈ ({y,i} : Finset Y), ∀ z' ∈ ({y,i} : Finset Y), z ≠ z' → ¬ Link e t z z' := by
      simp only [mem_insert,mem_singleton]
      rintro z (rfl|rfl) z' (rfl|rfl) h l
      · exact h rfl
      · exact no l
      · exact no (l.symm b.old)
      · exact h rfl
    simpa [ne] using separated b.old _ sep
  have cmp := integral_mono_on_of_le_Ioo w.width.le intervalIntegrable_const
    (mass_int b.old B T) two
  rw [w.amount,integral_const,smul_eq_mul] at cmp
  linarith
end Expansion

end
end RobustWeights
