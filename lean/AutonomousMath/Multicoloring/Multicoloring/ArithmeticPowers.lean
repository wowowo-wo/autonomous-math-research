import Multicoloring.ArithmeticLower
import Multicoloring.ArithmeticCircuit
import Multicoloring.KneserProfile

/-! A doubling chain forces exponentially late attainment. -/

namespace Multicoloring.Arithmetic

def chain (h : ℕ) : Data (Fin (h+1)) (Fin h) :=
  ⟨fun i => ![i.castSucc,i.castSucc,i.succ],Fin.last h⟩

theorem chain_order (h : ℕ) :
    Nat.card (Data.Vertex (Fin (h+1)) (Fin h)) = 12 + 43*h := by
  rw [Data.order,Nat.card_fin,Nat.card_fin]
  omega

theorem chain_exact (h d : ℕ) :
    Feasible (chain h).D (chain h).o d 0 ↔ 2^h ∣ d := by
  constructor
  · rintro ⟨x,_,out,eq⟩
    have scale (i : Fin (h+1)) : x i = 2^i.val * x 0 := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have e := eq i
        change x i.castSucc + x i.castSucc ≤ x i.succ ∧
          x i.succ ≤ x i.castSucc + x i.castSucc + 0 at e
        rw [show x i.succ = x i.castSucc + x i.castSucc by omega, ih, Fin.val_succ,
          Fin.val_castSucc, pow_succ, mul_assoc, two_mul, mul_add]
    exact ⟨x 0, out.symm.trans (scale (Fin.last h))⟩
  · rintro ⟨m,rfl⟩
    refine ⟨fun i => 2^i.val*m,fun i => ?_,rfl,fun i => ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt))
    · simp [chain, pow_succ, mul_assoc, two_mul, mul_add]

def multiples (k : ℕ) : AddSubmonoid ℕ where
  carrier := {n | k ∣ n}
  zero_mem' := dvd_zero _
  add_mem' := dvd_add

end Multicoloring.Arithmetic
