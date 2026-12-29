import SumRank.Potentials

/-! # Magnifying separated rectangle differences along a row sequence -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {n r : ℕ} {A : Fin n → Fin n → ℝ} {e t : ℝ}

theorem stretch (big : ∀ i j k l, i < j → j < k → k < l → e < rect A i j k l)
    {i j k l : Fin n} (h : i < j) (g : j < k) (q : k < l) :
    ((j.val-i.val : ℕ) : ℝ)*e < rect A i j k l := by
  suffices ∀ m : ℕ, ∀ x : Fin n, x < j → j.val - x.val = m → (m : ℝ)*e < rect A x j k l from
    this _ i h rfl
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro x hx eq
    by_cases b : m = 0
    · subst m
      simpa using big x j k l hx g q
    let y : Fin n := ⟨x.val+1,by omega⟩
    have xy : x < y := by simp only [y,Fin.lt_def]; omega
    have yj : y < j := by simp only [y,Fin.lt_def]; omega
    have s := ih y yj (by dsimp [y]; omega)
    have f := big x y k l xy (yj.trans g) q
    unfold rect at *
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

theorem separated (A : Fin n → Fin n → ℝ) {k : ℕ} (len : r*k+r ≤ n)
    (kp : 0 < k) (nn : 0 ≤ t) (en : 0 ≤ e) (cost : t ≤ k*e)
    (big : (∀ i j a b, i < j → j < a → a < b → e < rect A i j a b) ∨
      (∀ i j a b, i < j → j < a → a < b → rect A i j a b < -e)) :
    Minor A r t := by
  have m (i : Fin r) : (i.val+1)*k ≤ r*k := Nat.mul_le_mul_right _ i.isLt
  let x : Fin r → Fin n := fun i => ⟨i.val*k,by have := m i; rw [Nat.add_mul,one_mul] at this; omega⟩
  let y : Fin r → Fin n := fun i => ⟨r*k+i.val,by omega⟩
  have far (i j : Fin r) (s : i < j) : k ≤ (x j).val - (x i).val := by
    have u : (i.val+1)*k ≤ j.val*k := Nat.mul_le_mul_right _ s
    rw [Nat.add_mul,one_mul] at u
    dsimp [x]
    omega
  have bx (i j : Fin r) (s : i < j) : x i < x j := by have := far i j s; omega
  have by' : StrictMono y := by intro i j h; simp only [y,Fin.lt_def]; omega
  have xy (i j : Fin r) : x i < y j := by
    have := m i
    rw [Nat.add_mul,one_mul] at this
    simp only [x,y,Fin.lt_def]
    omega
  have mag (i j : Fin r) (s : i < j) :
      t ≤ (((x j).val - (x i).val : ℕ) : ℝ)*e :=
    cost.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (far i j s)) en)
  rcases big with pos|neg
  · refine ⟨x,y,monge nn (fun i j a b s u => ?_)⟩
    exact (mag i j s).trans_lt (stretch pos (bx _ _ s) (xy _ _) (by' u))
  let D (i j : Fin n) := -A i j
  have l (i j a b : Fin n) (h : i < j) (g : j < a) (q : a < b) : e < rect D i j a b := by
    have := neg _ _ _ _ h g q
    unfold rect at *
    dsimp [D]
    linarith
  refine ⟨x,fun i => y i.rev,monge nn (fun i j a b s u => ?_)⟩
  have := (mag i j s).trans_lt
    (stretch l (bx _ _ s) (xy _ _) (by' (Fin.rev_lt_rev.mpr u)))
  unfold rect at this
  dsimp only [D] at this
  linarith

end
end SumRank
