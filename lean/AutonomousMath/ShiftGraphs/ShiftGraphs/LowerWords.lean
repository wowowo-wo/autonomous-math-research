import ShiftGraphs.Paths

/-! # Expanding length-`j` jumps into individual slides -/

namespace ShiftGraphs.Lower

variable {A : Type} {D F : A → A → Prop} {j n m : ℕ} {x y : Word A}

/-- The positions spaced `j` apart, starting at zero, have distinct symbols. -/
def Distinct (j n : ℕ) (x : Word A) : Prop :=
  ∀ u v : ℕ, u < v → j * v < n → x (j * u) ≠ x (j * v)

private theorem forward (hjn : j < n) (vx : Valid D n x) (vy : Valid D n y)
    (hover : ∀ i : ℕ, i + j < n → x (i + j) = y i) :
    Path D n x y j (j : ℤ) := by
  let w : Word A := fun i => if i < j then x i else y (i - j)
  have hleft (i : ℕ) (hi : i < n) : w i = x i := by
    by_cases h : i < j
    · simp [w, h]
    · have hh := hover (i - j) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hh
      simpa [w, h] using hh.symm
  have hright (i : ℕ) : w (i + j) = y i := by simp [w]
  have vw : Valid D (n + j) w := by
    intro i hi
    by_cases h : i + 1 < n
    · rw [hleft i (by omega), hleft _ h]
      exact vx _ h
    · have h1 : i = i - j + j := by omega
      have h2 : i + 1 = i - j + 1 + j := by omega
      conv_lhs => rw [h1, hright]
      conv_rhs => rw [h2, hright]
      exact vy (i - j) (by omega)
  have run (k : ℕ) (hk : k ≤ j) : Path D n x (fun i => w (i + k)) k (k : ℤ) := by
    induction k with
    | zero =>
      exact .stay vx (fun i hi => (hleft i hi).symm)
    | succ k ih =>
      rw [Nat.cast_succ]
      apply (ih (by omega)).right
      · intro i hi
        simpa only [show i + 1 + (k + 1) = i + (k + 1) + 1 by omega] using
          vw (i + (k + 1)) (by omega)
      · intro i _
        exact congrArg w (by omega)
  exact (run j le_rfl).change (fun i _ => hright i)

private def expand (j : ℕ) (seg : A → A → Word A) (x : Word A) : Word A :=
  fun t => seg (x (t / j)) (x (t / j + 1)) (t % j)

private theorem expand_at (hj : 1 ≤ j) (seg : A → A → Word A)
    (x : Word A) (a b : ℕ) (hb : b < j) :
    expand j seg x (j * a + b) = seg (x a) (x (a + 1)) b := by
  simp [expand, Nat.mul_add_div hj, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]

private theorem expand_zero (hj : 1 ≤ j) {seg : A → A → Word A}
    (first : ∀ x y, seg x y 0 = x) (x : Word A) (a : ℕ) :
    expand j seg x (j * a) = x a := by
  simpa [first] using expand_at hj seg x a 0 hj

private theorem expand_valid (hj : 1 ≤ j) (hn : n ≤ j * m + 1)
    {seg : A → A → Word A} (first : ∀ x y, seg x y 0 = x)
    (good : ∀ x y, F x y → Valid D (j + 1) (seg x y) ∧ seg x y j = y)
    (vx : Valid F (m + 1) x) : Valid D n (expand j seg x) := by
  intro i hi
  have hm : i / j < m := (Nat.div_lt_iff_lt_mul hj).mpr (by rw [Nat.mul_comm]; omega)
  have hmod := Nat.mod_lt i hj
  have hdiv := Nat.div_add_mod i j
  obtain ⟨vs, last⟩ := good _ _ (vx (i / j) (by omega))
  have heq : expand j seg x (i + 1) =
      seg (x (i / j)) (x (i / j + 1)) (i % j + 1) := by
    by_cases h : i % j + 1 < j
    · rw [← expand_at hj seg x (i / j) _ h, ← Nat.add_assoc, Nat.div_add_mod]
    · have hrem : i % j + 1 = j := by omega
      have hh : i + 1 = j * (i / j + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hh, expand_zero hj first, hrem, last]
  rw [heq]
  exact vs (i % j) (by omega)

private theorem expand_slide (hj : 1 ≤ j) (hn : n ≤ j * m + 1)
    {seg : A → A → Word A} (first : ∀ x y, seg x y 0 = x)
    (sl : Slide (m + 1) x y) (i : ℕ) (hi : i + j < n) :
    expand j seg x (i + j) = expand j seg y i := by
  have hsum := Nat.div_add_mod i j
  have hm : i / j + 1 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hj
    rw [Nat.mul_add, Nat.mul_one]
    omega
  unfold expand
  rw [Nat.add_div_right _ hj, Nat.add_mod_right, sl (i / j) (by omega)]
  by_cases h : i % j = 0
  · rw [h, first, first]
  · have hlt : i / j + 1 < m := by
      refine Nat.lt_of_mul_lt_mul_left (show j * (i / j + 1) < j * m from ?_)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [sl (i / j + 1) (by omega)]

/-- Pick one witness per jump. Cutting off the last witness at length `n`
preserves the overlap of a sliding pair. -/
theorem interpolate (hj : 1 ≤ j) (hjn : j < n) (hn : n ≤ j * m + 1)
    (lift : ∀ a b, F a b → Jump D j a b)
    (diff : ∀ x, Valid F (m + 1) x → ∀ a b, a < b → b ≤ m → x a ≠ x b) :
    ∃ f : Word A → Word A,
      (∀ x, Valid F (m + 1) x → Valid D n (f x) ∧ Distinct j n (f x)) ∧
      ∀ x y, Valid F (m + 1) x → Valid F (m + 1) y → Slide (m + 1) x y →
        Path D n (f x) (f y) j (j : ℤ) := by
  have witness (a b : A) : ∃ w : Word A, w 0 = a ∧ (F a b → Valid D (j + 1) w ∧ w j = b) := by
    by_cases h : F a b
    · obtain ⟨w, vw, hfirst, hlast⟩ := lift a b h
      exact ⟨w, hfirst, fun _ => ⟨vw, hlast⟩⟩
    · exact ⟨fun _ => a, rfl, fun hf => (h hf).elim⟩
  choose seg hfirst hgood using witness
  refine ⟨expand j seg, ?_, ?_⟩
  · intro x vx
    refine ⟨expand_valid hj hn hfirst hgood vx, ?_⟩
    intro u v huv hv
    rw [expand_zero hj hfirst, expand_zero hj hfirst]
    exact diff x vx u v huv (Nat.le_of_mul_le_mul_left (by omega) hj)
  · intro x y vx vy sl
    exact forward hjn (expand_valid hj hn hfirst hgood vx)
      (expand_valid hj hn hfirst hgood vy) (expand_slide hj hn hfirst sl)

end ShiftGraphs.Lower
