import Quasiflats.Embedding
import Quasiflats.Coordinates
import Quasiflats.Euclidean

/-! # A Euclidean net at every prescribed scale -/


namespace Quasiflats
noncomputable section
open Finset Equiv

namespace Action
variable {n : ℕ} {X : Type*} [Nonempty X] (A : Action n X)

theorem net (pr : A.Proper) (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    ∃ (q : ℕ) (B : ℝ) (F : L n → X) (f : L n → (Fin n → ℝ)),
      0 < q ∧ 0 < B ∧ A.Period q F ∧ Function.Injective F ∧
      (∀ u v, f (u+v) = f u + f v) ∧
      (∀ z : L n, ∃ v, ∀ i, f v i = B * (z i : ℝ) / (q : ℝ)) ∧
      (∀ u v, euclid (f u) (f v) ≤ 2 * Real.sqrt n * A.d (F u) (F v) ∧
        A.d (F u) (F v) ≤ 2 * Real.sqrt n * euclid (f u) (f v)) ∧
      ∀ x : Fin n → ℝ, ∃ v, euclid (f v) x ≤ δ := by
  have hn' : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let r := δ / Real.sqrt n
  have hr := div_pos hd hn'
  obtain ⟨B,hB,g⟩ := (A.length pr).coordinates hr
  obtain ⟨q,hq⟩ := exists_nat_gt (B / r)
  have qp : 0 < q := Nat.cast_pos (α := ℝ) |>.mp ((div_pos hB hr).trans hq)
  obtain ⟨f,add,grid,up,low,dense⟩ := g q (by
    rw [mul_comm]; exact ((div_lt_iff₀ hr).mp hq).le)
  obtain ⟨F,p,inj,bil⟩ := A.fine pr qp (show (0:ℝ) < 1 / 8 by norm_num) (by norm_num)
  refine ⟨q,B,F,f,qp,hB,p,inj,add,grid,?_,?_⟩
  · intro u v
    have t : 0 ≤ A.tau (u-v) / q := div_nonneg (A.tau_nn _) (Nat.cast_nonneg _)
    obtain ⟨a,b⟩ := bil u v
    constructor
    · refine (euclid_le (mul_nonneg (by norm_num) t) (up u v)).trans ?_
      rw [mul_assoc, mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [t,a]) hn'.le
    have hl := (low u v).trans (sum_le (f u) (f v))
    have q1 : (1:ℝ) ≤ q := Nat.one_le_cast.mpr qp
    have z : 1+(1/8)/(q:ℝ) ≤ 2 := by
      have : (1/8:ℝ)/q ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    exact b.trans ((mul_le_mul_of_nonneg_right z t).trans (by linarith only [hl]))
  intro x
  obtain ⟨v,c⟩ := dense x
  exact ⟨v,(euclid_le hr.le c).trans_eq (mul_div_cancel₀ δ hn'.ne')⟩

end Action

end
end Quasiflats
