import Recover.Stage
import Recover.Cap

/-! # Choosing the two parameters without advice -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U : Domain X}

/-- Paying for every ordered pair gives a universal stopping rule. -/
theorem inspect (S : Domain X) (b : Bill X)
    (h : ∀ d ∈ S, (Fintype.card X:ℝ)^2 ≤ b d) :
    Plan (fun T => T.Subsingleton) S b := by
  refine Plan.batch univ (fun d _ => .done ?_ ?_)
  · intro e he f hf
    funext x y
    exact (he.2 (x,y) (mem_univ _)).trans (hf.2 (x,y) (mem_univ _)).symm
  intro e he
  simp [sub_nonneg, ← pow_two, h e he.1]

namespace Restart
open Real

structure Trials (U : Domain X) (L : ℕ) (K : Table X → ℕ) (a : Bill X) : Prop where
  pos : 0 < L
  npos : 0 < Fintype.card X
  nn : ∀ d ∈ U, 0 ≤ a d
  run : ∀ j D : ℕ, Fintype.card X ≤ j → L ≤ D → D ≤ Fintype.card X →
    ∃ P : Goal X, Plan P U (fun d => 512*((j:ℝ)*D + a d/D)) ∧
      ∀ S, S ⊆ U → P S → ¬S.Subsingleton → ∀ d ∈ S, j < K d

variable {L : ℕ} {K : Table X → ℕ} {a C : Bill X}

theorem inner (t : Trials U L K a) (j D : ℕ) (hj : Fintype.card X ≤ j)
    (hd : L ≤ D) (nc : ∀ d ∈ U, 0 ≤ C d)
    (next : ∀ T, T ⊆ U → (∀ d ∈ T, j < K d) → Plan (fun S => S.Subsingleton) T C) :
    Plan (fun S => S.Subsingleton) U (fun d => C d + stage (√(j*a d)) (j*D)) := by
  have dp := t.pos.trans_le hd
  have jp := t.npos.trans_le hj
  have d' : 0 < (D:ℝ) := by exact_mod_cast dp
  have j' : 0 < (j:ℝ) := by exact_mod_cast jp
  by_cases big : D ≤ Fintype.card X
  case neg =>
    apply inspect
    intro d h
    have le : (Fintype.card X:ℝ)^2 ≤ j*(D:ℝ) := by
      rw [pow_two]
      exact_mod_cast Nat.mul_le_mul hj (by omega : Fintype.card X ≤ D)
    linarith [sq_nonneg (Fintype.card X:ℝ), nc d h, large (R := √(j*a d)) (show 0 ≤ j*(D:ℝ) by positivity)]
  obtain ⟨P,q,leaf⟩ := t.run j D hj hd big
  let E : Bill X := fun d => stage (√(j*a d)) (j*(2*D:ℕ))
  have ne : ∀ d ∈ U, 0 ≤ E d := by
    intro d _
    exact le_trans (by positivity) (large (by positivity))
  have endgame : ∀ T, T ⊆ U → P T → Plan (fun S => S.Subsingleton) T C := by
    intro T u g
    by_cases b : T.Subsingleton
    · exact .done b fun d h => nc d (u h)
    exact next T u (leaf T u g b)
  have r := inner t j (2*D) hj (by omega) nc next
  refine (q.cap (show 0 < 65536*(j*D) by positivity) nc ne endgame r).mono ?_
  intro d h
  unfold E
  push_cast
  rw [add_right_comm, add_comm _ (C d)]
  exact add_le_add_right (stage_step j' d' (t.nn d h)) _
termination_by Fintype.card X + 1 - D
decreasing_by omega

end Restart
end
end Recover
