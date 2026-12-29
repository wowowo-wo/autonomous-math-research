import MeanTree.Basic

/-! # Local radii in the distance between similarity rows -/

namespace MeanTree.Greedy
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {w : X → ℝ} {s : Kernel X} {b : ℝ} {k : ℕ}

theorem row_nn (hw : Prob w) (s : Kernel X) (x y : X) : 0 ≤ Q w s x y :=
  sum_nonneg fun z _ => mul_nonneg (hw.nn z) (abs_nonneg _)

theorem row_le (hw : Prob w) (hs : Similar s b) (x y : X) : Q w s x y ≤ b := by
  have h (z) : |s x z - s y z| ≤ b := by
    rw [abs_le]
    constructor <;> linarith [hs.nn x z, hs.nn y z, hs.le x z, hs.le y z]
  have le := sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (h z) (hw.nn z)
  rwa [← sum_mul,hw.total,one_mul] at le

theorem row_swap (w : X → ℝ) (s : Kernel X) (x y : X) : Q w s x y = Q w s y x :=
  sum_congr rfl fun z _ => congrArg (w z * ·) (abs_sub_comm _ _)

theorem row_triangle (hw : Prob w) (s : Kernel X) (x y z : X) :
    Q w s x z ≤ Q w s x y + Q w s y z := by
  unfold Q
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hw.nn a)

/-- A closed ball contains at least 1/(2k) mass, but the open ball at the
same radius contains at most that much, even when there are ties. -/
structure Radii (w : X → ℝ) (s : Kernel X) (b : ℝ) (k : ℕ) (R : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ R x
  le : ∀ x, R x ≤ b
  heavy : ∀ x, 1 ≤ 2 * (k : ℝ) * ∑ y, if Q w s x y ≤ R x then w y else 0
  light : ∀ x, 2 * (k : ℝ) * (∑ y, if Q w s x y < R x then w y else 0) ≤ 1

private theorem radius_point (hw : Prob w) (s : Kernel X) (hk : 1 ≤ k) (x : X) :
    ∃ c, (1 ≤ 2 * (k : ℝ) * ∑ y, if Q w s x y ≤ Q w s x c then w y else 0) ∧
      2 * (k : ℝ) * (∑ y, if Q w s x y < Q w s x c then w y else 0) ≤ 1 := by
  let big (c : X) := 1 ≤ 2 * (k : ℝ) * ∑ y, if Q w s x y ≤ Q w s x c then w y else 0
  let B := univ.filter big
  have ne : B.Nonempty := by
    obtain ⟨c,mem,hc⟩ := univ.exists_max_image (Q w s x) ⟨x,mem_univ _⟩
    refine ⟨c, mem_filter.mpr ⟨mem,?_⟩⟩
    have m (y) : Q w s x y ≤ Q w s x c := hc y (mem_univ y)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [big,m,ite_true,hw.total,mul_one]
    linarith
  obtain ⟨c,hc,least⟩ := B.exists_min_image (Q w s x) ne
  refine ⟨c, (mem_filter.mp hc).2, ?_⟩
  let A := univ.filter fun y => Q w s x y < Q w s x c
  by_cases ha : A.Nonempty
  · obtain ⟨a,mem,largest⟩ := A.exists_max_image (Q w s x) ha
    have small : ¬big a := fun h =>
      not_lt_of_ge (least a (mem_filter.mpr ⟨mem_univ _,h⟩)) (mem_filter.mp mem).2
    apply le_trans _ (le_of_not_ge small)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun y _ => ?_
    by_cases low : Q w s x y < Q w s x c
    · rw [ite_eq_left low, ite_eq_left (largest y (mem_filter.mpr ⟨mem_univ _,low⟩))]
    · rw [ite_eq_right low]
      split
      · exact hw.nn _
      · exact le_rfl
  · have none (y) : ¬Q w s x y < Q w s x c := fun h =>
      ha ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp [none]

theorem choose_radii (hw : Prob w) (hs : Similar s b) (hk : 1 ≤ k) :
    ∃ R, Radii w s b k R := by
  choose c h using radius_point hw s hk
  exact ⟨fun x => Q w s x (c x), fun x => row_nn hw s x (c x),
    fun x => row_le hw hs x (c x), fun x => (h x).1, fun x => (h x).2⟩

end
end MeanTree.Greedy
