import PlanarHull.Strip

/-! # A single subdivision for every band size

The indices from n³ up to but excluding (n+1)³ carry common width n²
and spacing m(n). Their number exceeds 3n². The spacing is chosen
so that the prescribed modulus already pays for all indices in the band.
-/

namespace PlanarHull
noncomputable section

namespace Schedule

private theorem exists_bin (j : ℕ) : ∃ k : ℕ, j < (k+1)^3 :=
  ⟨j, (Nat.lt_succ_self j).trans_le (Nat.le_self_pow (by decide) _)⟩

def bin (j : ℕ) := Nat.find (exists_bin j)

theorem upper (j : ℕ) : j < (bin j + 1)^3 := Nat.find_spec (exists_bin j)

theorem at_bin (n j : ℕ) (start : n^3 ≤ j) (finish : j < n^3 + 3*(n*n)) :
    bin j = n := by
  apply le_antisymm
  · refine Nat.find_min' (exists_bin j) ?_
    nlinarith
  by_contra! small
  have h := Nat.pow_le_pow_left (show bin j + 1 ≤ n by omega) 3
  exact (upper j).not_ge (h.trans start)

variable (m : ℕ → ℕ)

def height : ℕ → ℤ
  | 0 => 0
  | j+1 => height j + m (bin j)

def rows (pos : ∀ n, 0 < m n) : Rows where
  t := height m
  inc := strictMono_nat_of_lt_succ (by
    intro i
    rw [height]
    exact lt_add_of_pos_right _ (Int.natCast_pos.mpr (pos _)))
  width j := bin j * bin j

theorem arithmetic (n i : ℕ) (hi : i ≤ 3*(n*n)) :
    height m (n^3+i) = height m (n^3) + (i : ℤ) * m n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step : bin (n^3+i) = n := at_bin _ _ (by omega) (by omega)
    rw [Nat.add_succ, height, ih (by omega), step, Nat.cast_succ]
    rw [add_mul, one_mul, add_assoc]

theorem sparse (pos : ∀ n, 0 < m n) {ω : ℕ → ℝ}
    (cost : ∀ n : ℕ, (((n+1)^3 : ℕ) : ℝ) ≤ ω (m n)) (i : ℕ) :
    ((i+1 : ℕ) : ℝ) ≤ ω ((rows m pos).t (i+1) - (rows m pos).t i).natAbs := by
  change _ ≤ ω (height m (i+1) - height m i).natAbs
  rw [height, add_sub_cancel_left, Int.natAbs_natCast]
  exact le_trans (Nat.cast_le.mpr (upper i)) (cost _)

def band (pos : ∀ n, 0 < m n) (n : ℕ) : Band (rows m pos).widthAt (n*n) where
  m := m n
  pos := pos n
  x i := (0, height m (n^3 + i))
  eq := by
    intro i j hij hj
    have fixed : (rows m pos).Constant (n*n) (n^3+i) (n^3+j) := by
      intro k lo hi
      change bin k * bin k = _
      rw [at_bin n k (by omega) (by omega)]
    have eq := (rows m pos).column (n*n) _ _ fixed (by omega)
    change (steps _ (0, height m (n^3+i)) (0, height m (n^3+j)) : ℤ) =
      height m (n^3+j) - height m (n^3+i) +
      min ((↑(n^3+j) : ℤ) - ↑(n^3+i)) (2*(↑(n*n) : ℤ)) at eq
    rw [arithmetic m n j hj, arithmetic m n i (hij.trans hj),
      show ((↑(n^3+j) : ℤ) - ↑(n^3+i)) = (j:ℤ) - i by omega,
      show height m (n^3) + (j:ℤ)*m n - (height m (n^3)+(i:ℤ)*m n) =
        ((j:ℤ)-i)*m n by rw [add_sub_add_left_eq_sub, sub_mul]] at eq
    unfold dist
    rw [arithmetic m n j hj, arithmetic m n i (hij.trans hj)]
    exact_mod_cast eq

end Schedule

/-- The same width function has uniformly controlled distance increase
and contains every prescribed finite band of square width. -/
theorem plane (ω : ℕ → ℝ) (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (large : ∀ n : ℕ, ∃ m : ℕ, (n:ℝ) ≤ ω m) :
    ∃ w : ℤ → ℕ, (∀ p q : Pt, dist w p q ≤ (man p q : ℝ) + 1 + ω (man p q)) ∧
      ∀ n : ℕ, 0 < n → Nonempty (Band w (n*n)) := by
  let m (n : ℕ) := (large ((n+1)^3)).choose + 1
  have pos (n : ℕ) : 0 < m n := Nat.succ_pos _
  have paid (n : ℕ) : (((n+1)^3 : ℕ) : ℝ) ≤ ω (m n) :=
    (large ((n+1)^3)).choose_spec.trans (mono (Nat.le_succ _))
  exact ⟨(Schedule.rows m pos).widthAt,
    (Schedule.rows m pos).global nn mono (Schedule.sparse m pos paid),
    fun n _ => ⟨Schedule.band m pos n⟩⟩

end
end PlanarHull
