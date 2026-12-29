import RobustWeights.QueryMetric

/-! # A single answer cannot fit both inputs -/

namespace RobustWeights.Query
noncomputable section
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] {a : ℝ}

/-- Either requested tolerance is allowed at each individual coordinate. -/
def Accurate (f z : X → ℝ) : Prop :=
  ∀ i, |z i - f i| ≤ 1 / (10 * Fintype.card X) ∨ |z i - f i| ≤ f i / 10

theorem accurate_exact (f : X → ℝ) : Accurate f f := by
  intro i
  left
  rw [sub_self, abs_zero]
  exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- A successful output on our test family identifies the short pair. -/
def decode (z : X → ℝ) : Finset X :=
  univ.filter fun i => 10 * (Fintype.card X : ℝ) * z i < 9

private theorem remote {f z : X → ℝ} (hf : Accurate f z)
    {n : ℝ} (hn : n = Fintype.card X) (hp : 0 < n) (i : X) (large : 1 ≤ n * f i) :
    9 ≤ 10 * n * z i := by
  have den : 0 < 10 * n := by linarith
  rcases hf i with h | h
  · rw [← hn] at h
    linarith only [(le_div_iff₀ den).mp ((neg_le_abs _).trans h), large]
  · have h' := (neg_le_abs _).trans h
    linarith only [mul_le_mul_of_nonneg_left h' hp.le, large]

private theorem high {g z : X → ℝ} (hg : Accurate g z)
    {n : ℝ} (hn : n = Fintype.card X) (hp : 0 < n) (i : X) (lo : 9 ≤ 10 * n * z i) :
    4 ≤ 5 * n * g i := by
  have den : 0 < 10 * n := by linarith
  rcases hg i with h | h
  · rw [← hn] at h
    linarith only [(le_div_iff₀ den).mp ((le_abs_self _).trans h), lo]
  · have h' := (le_abs_self _).trans h
    linarith only [mul_le_mul_of_nonneg_left h' hp.le, lo]

private theorem excess {i j : X} (ij : i ≠ j) {g : X → ℝ}
    (norm : ∑ x, g x = 1) {n : ℝ} (hn : n = Fintype.card X) (h4 : 4 ≤ n)
    (hi : 4 ≤ 5 * n * g i) (hj : 4 ≤ 5 * n * g j)
    (rest : ∀ y, y ≠ i → y ≠ j → 5 * n - 1 ≤ 5 * n * (n - 1) * g y) :
    False := by
  let T := univ.erase j
  let R := T.erase i
  have hiT : i ∈ T := mem_erase.mpr ⟨ij, mem_univ _⟩
  have nt : 4 ≤ Fintype.card X := by exact_mod_cast hn ▸ h4
  have card : (R.card : ℝ) = n - 2 := by
    unfold R
    rw [card_erase_of_mem hiT]
    unfold T
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_one, ← hn]
    ring
  have outside : (n - 2) * (5 * n - 1) ≤ 5 * n * (n - 1) * ∑ x ∈ R, g x := by
    rw [← card, ← nsmul_eq_mul, ← sum_const, mul_sum]
    apply sum_le_sum
    intro x hx
    exact rest x (mem_erase.mp hx).1 (mem_erase.mp (mem_erase.mp hx).2).1
  have sum : (∑ x ∈ R, g x) + g i + g j = 1 := by
    rw [sum_erase_add T g hiT, sum_erase_add univ g (mem_univ j), norm]
  have hp : 0 ≤ n - 1 := by linarith
  linarith only [outside, mul_le_mul_of_nonneg_left hi hp, mul_le_mul_of_nonneg_left hj hp,
    congrArg (fun x => 5 * n * (n - 1) * x) sum, h4]

theorem Rule.decode_flat (W : Rule X a) (ha : 0 < a) (h4 : 4 ≤ Fintype.card X)
    {z : X → ℝ} (ok : Accurate (W.w (flat a) univ) z) : decode z = ∅ := by
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (by omega)
  ext x
  simp only [decode, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
  apply remote ok rfl hp x
  simpa using (W.uniform (ultra_flat ha).1 (fun _ _ _ _ => rfl) (mem_univ x)).ge

/-- For a sufficiently short hidden pair, even a mixed-tolerance answer
identifies precisely its two endpoints. -/
theorem Rule.identify (W : Rule X a) (ha : 0 < a) (h4 : 4 ≤ Fintype.card X) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ ∀ P : Finset X, P.card = 2 → ∀ z : X → ℝ,
      Accurate (W.w (hidden a r P) univ) z → decode z = P := by
  let n : ℝ := Fintype.card X
  have hn : 4 ≤ n := by unfold n; exact_mod_cast h4
  have hp : 0 < n := by linarith
  have hp' : 0 < 5 * n * (n - 1) := mul_pos (by linarith) (by linarith)
  obtain ⟨δ, hd, localize⟩ := W.locality _ (one_div_pos.mpr hp')
  let r := min (a / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos ha) (half_pos hd)
  have hra : r < a := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha)
  have hrd : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd)
  refine ⟨r, hr, hra, ?_⟩
  intro P hP z alt
  obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp hP
  let d : Table X := hidden a r {i,j}
  have metric : Strict d := (ultra_hidden hr hra.le _).1
  let g := W.w d univ
  have eq : g i = g j := by
    let p := Equiv.swap i j
    have perm (x : X) : p x ∈ ({i,j} : Finset X) ↔ x ∈ ({i,j} : Finset X) := by
      simp only [p, Equiv.swap_apply_def, mem_insert, mem_singleton]
      grind
    have iso (x y : X) : d (p x) (p y) = d x y := by
      simp only [d, hidden, perm, p.injective.eq_iff]
    simpa [g, p] using (W.symm d metric univ p (by simp)
      (fun x _ y _ => iso x y) i (mem_univ _)).symm
  have rest (y : X) (yi : y ≠ i) (yj : y ≠ j) :
      5 * n - 1 ≤ 5 * n * (n - 1) * g y := by
    let T := univ.erase j
    have iT : i ∈ T := mem_erase.mpr ⟨ij, mem_univ _⟩
    have yT : y ∈ T := mem_erase.mpr ⟨yj, mem_univ _⟩
    have old : (n - 1) * W.w d T y = 1 := by
      have eq (u : X) (hu : u ∈ T) (v : X) (hv : v ∈ T) : d u v = flat a u v := by
        have uj := (mem_erase.mp hu).1
        have vj := (mem_erase.mp hv).1
        simp only [d, hidden, flat, mem_insert, mem_singleton]
        grind
      have h := W.uniform metric eq yT
      have card : (T.card : ℝ) = n - 1 := by
        unfold T n
        rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
      rwa [card] at h
    have lo := localize d metric T i iT y yT j (notMem_erase _ _)
      (fun _ h => mem_erase.mpr ⟨h,mem_univ _⟩)
      (by simpa [d, hidden, ij] using hrd) (by simp [d, hidden, yi.symm, yi, yj])
    rw [show insert j T = univ from insert_erase (mem_univ j)] at lo
    have delta := (le_div_iff₀ hp').mp ((neg_le_abs _).trans lo)
    linarith only [delta, congrArg (fun x => 5 * n * x) old]
  ext x
  simp only [decode, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro small
    by_contra! h
    have lo : 1 ≤ n * g x := by
      apply (mul_le_mul_iff_right₀ (show 0 < 5 * (n - 1) by linarith)).mp
      linarith only [rest x h.1 h.2]
    exact small.not_ge (remote alt rfl hp x lo)
  · intro endpoint
    by_contra! big
    have hx : 4 ≤ 5 * n * g x := high alt rfl hp x big
    have hi : 4 ≤ 5 * n * g i := by
      rcases endpoint with rfl | rfl
      · exact hx
      · rwa [eq]
    exact excess ij (W.norm d metric univ ⟨i, mem_univ _⟩) rfl hn hi
      (show 4 ≤ 5 * n * g j by rwa [← eq]) rest

end
end RobustWeights.Query
