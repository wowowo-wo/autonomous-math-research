import PlaneFit.Trail
import Mathlib.Tactic.FieldSimp

/-! A reserve on each edge at the scale of its enclosing subwalk. -/
namespace PlaneFit
open Real
variable {V : Type*}

noncomputable def fee (r : V → V → ℝ) (h : V → ℝ) (i j : V) : ℝ :=
  r i j / (|h j - h i| + √(r i j))

noncomputable def credit (r : V → V → ℝ) (h : V → ℝ) (s : ℝ) (i j : V) : ℝ :=
  10^9 * fee r h i j - 10^8 * (r i j / (|h j - h i| + 100*s))

variable {r : V → V → ℝ} {h : V → ℝ} {A B : ℝ} {i j : V}

theorem fee_nn (hr : 0 < r i j) : 0 ≤ fee r h i j :=
  div_nonneg hr.le (add_nonneg (abs_nonneg _) (sqrt_nonneg _))

theorem credit_mono (hr : 0 < r i j) (a : 0 < A) (b : A ≤ B) :
    credit r h A i j ≤ credit r h B i j := by
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact div_le_div_of_nonneg_left hr.le (by positivity)
    (by linarith only [b])

theorem credit_lower (hr : 0 < r i j) (a : √(r i j) ≤ A) :
    900000000 * fee r h i j ≤ credit r h A i j := by
  have hpos := sqrt_pos_of_pos hr
  have le : r i j / (|h j-h i| + 100*A) ≤ fee r h i j :=
    div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
  unfold credit
  linarith only [le]

theorem credit_upper (hr : 0 < r i j) (a : 0 ≤ A) :
    credit r h A i j ≤ 10^9 * fee r h i j :=
  sub_le_self _ (by positivity)

private theorem fraction_gain {x t : ℝ} (ha : 0 < A) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hu : x ≤ 100*A) :
    100000000 * (t / (x + 100*A)) ≥
      100000000 * (t / (x + 100*(11*A/10))) + 500 * (t/A) := by
  have hp : (x+110*A)*(x+100*A) ≤ 42000*A^2 := by
    calc
      _ ≤ (210*A)*(200*A) := mul_le_mul (by linarith) (by linarith)
            (by positivity) (by positivity)
      _ = _ := by ring
  have h : 0 ≤ (2000000*A^2 - (x+110*A)*(x+100*A))*t :=
    mul_nonneg (by nlinarith only [hp,sq_nonneg A]) ht
  rw [show 100*(11*A/10) = 110*A by ring]
  field_simp
  linarith only [h]

theorem credit_gain (hr : 0 < r i j) (ha : 0 < A) (hb : 11*A/10 ≤ B)
    (hu : |h j-h i| ≤ 100*A) :
    credit r h A i j + 500 * (r i j / A) ≤ credit r h B i j := by
  apply le_trans _ (credit_mono hr (by positivity) hb)
  unfold credit
  linarith only [fraction_gain ha hr.le (abs_nonneg _) hu]

theorem total_compare {f g : V → V → ℝ} (l : Edges V)
    (c : ∀ i j, (i,j) ∈ l → f i j ≤ g i j) : total f l ≤ total g l := by
  induction l with
  | nil => exact le_rfl
  | cons e t ih =>
    cases e
    rw [total_cons,total_cons]
    exact add_le_add (c _ _ (by simp)) (ih (fun i j m => c i j (List.mem_cons_of_mem _ m)))

theorem credit_raise (hr : ∀ i j, 0 < r i j) (l : Edges V)
    (ha : 0 < A) (hb : 11*A/10 ≤ B) (hu : ∀ i j, (i,j) ∈ l → |h j-h i| ≤ 100*A) :
    total (credit r h A) l + 500 * (total r l / A) ≤ total (credit r h B) l := by
  induction l with
  | nil => simp
  | cons e u ih =>
    rcases e with ⟨x,y⟩
    simp only [total_cons,add_div,mul_add]
    linarith only [credit_gain (hr x y) ha hb (hu x y (by simp)),
      ih (fun i j g => hu i j (List.mem_cons_of_mem _ g))]

end PlaneFit
