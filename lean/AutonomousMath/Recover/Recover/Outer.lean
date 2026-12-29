import Recover.Restart

/-! # Restart after the model weight falls below the threshold -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}

namespace Restart
open Real
variable {L : ℕ} {K : Table X → ℕ} {a : Bill X}

private theorem start_nn {j L : ℕ} {a : ℝ} : 0 ≤ start j a L := by
  unfold start
  positivity

theorem outer (t : Trials U L K a) (j : ℕ) (hj : Fintype.card X ≤ j) :
    Plan (fun S => S.Subsingleton) U (fun d => cost (K d) j (a d) L) := by
  have jp := t.npos.trans_le hj
  have j' : 0 < (j:ℝ) := by exact_mod_cast jp
  have lp : 1 ≤ (L:ℝ) := by exact_mod_cast t.pos
  by_cases big : (Fintype.card X)^2 ≤ j
  · apply inspect
    intro d _
    have hh : (Fintype.card X:ℝ)^2 ≤ j := by exact_mod_cast big
    have jl : (j:ℝ) ≤ j*L := le_mul_of_one_le_right j'.le lp
    have le : (j:ℝ) ≤ start j (a d) L := le_trans jl (le_add_of_nonneg_left (sqrt_nonneg _))
    linarith [cost_large (k := (K d:ℝ)) (a := a d) j'.le (by positivity : (0:ℝ) ≤ L)]
  let C : Bill X := fun d => if j < K d then cost (K d) (2*j) (a d) L else 0
  have cn : ∀ d ∈ U, 0 ≤ C d := by
    intro d _
    unfold C
    split
    · exact le_trans (mul_nonneg (by norm_num) (by unfold start; positivity))
        (cost_large (by positivity) (by positivity))
    exact le_rfl
  have next : ∀ T, T ⊆ U → (∀ d ∈ T, j < K d) → Plan (fun S => S.Subsingleton) T C := by
    intro T sub h
    refine ((outer t (2*j) (by omega)).restrict sub).mono ?_
    intro d hd
    simp [C,h d hd]
  refine (inner t j L hj le_rfl cn next).mono ?_
  intro d hd
  unfold C
  split
  next h =>
    exact cost_step (by positivity) (t.nn d hd) (by positivity) (by exact_mod_cast h)
  next =>
    have h := small (sqrt_nonneg (j*a d)) (show 0 ≤ j*(L:ℝ) by positivity)
    have h' : 262144 * start j (a d) L ≤ cost (K d) j (a d) L :=
      (mul_le_mul_of_nonneg_right (by norm_num) start_nn).trans
        (cost_large (by positivity) (by positivity))
    rw [zero_add]
    exact h.trans h'
termination_by Fintype.card X ^ 2 - j
decreasing_by omega

theorem adaptive (t : Trials U L K a) (dominates : ∀ d ∈ U, Fintype.card X ≤ K d) :
    Plan (fun S => S.Subsingleton) U
      (fun d => 8388608 * (√(K d * a d) + K d * (L:ℝ))) := by
  refine (outer t (Fintype.card X) le_rfl).mono ?_
  intro d hd
  have l := start_mono (t.nn d hd) (show 0 ≤ (L:ℝ) by positivity)
    (show (Fintype.card X:ℝ) ≤ K d by exact_mod_cast dominates d hd)
  have u := start_nn (L := L) (a := a d) (j := Fintype.card X)
  unfold cost
  rw [max_eq_left (show start (Fintype.card X) (a d) L ≤ 2*start (K d) (a d) L by linarith)]
  unfold start at *
  linarith

end Restart

end
end Recover
