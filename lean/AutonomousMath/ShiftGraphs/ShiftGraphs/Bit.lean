import ShiftGraphs.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-! # Color reduction along arithmetic progressions -/

namespace ShiftGraphs

variable {A : Type}

/-- Record a differing bit and its value on the left. Equal inputs use a separate symbol. -/
private theorem compareBits (I : Type) :
    ∃ f : (I → Bool) → (I → Bool) → Option (I × Bool),
      ∀ x y z, f x y = f y z → x = y ∧ y = z := by
  classical
  let R (x y : I → Bool) (t : Option (I × Bool)) : Prop :=
    (t = none ∧ x = y) ∨ ∃ i, t = some (i, x i) ∧ x i ≠ y i
  have choice (x y : I → Bool) : ∃ t, R x y t := by
    by_cases h : x = y
    · exact ⟨none, Or.inl ⟨rfl, h⟩⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact ⟨some (i, x i), Or.inr ⟨i, rfl, hi⟩⟩
  choose f hf using choice
  refine ⟨f, ?_⟩
  intro x y z e
  have h := hf x y
  rw [e] at h
  rcases h with ⟨h, hxy⟩ | ⟨i, h, hi⟩ <;>
    rcases hf y z with ⟨g, hyz⟩ | ⟨j, g, hj⟩
  · exact ⟨hxy, hyz⟩
  · cases h.symm.trans g
  · cases h.symm.trans g
  · have e' := Option.some.inj (h.symm.trans g)
    obtain ⟨rfl, he⟩ := Prod.mk.inj e'
    exact (hi he).elim

private theorem oneRound (k : ℕ) (hk : 5 ≤ k) :
    ∃ f : Fin ((2 ^ k)^2) → Fin ((2 ^ k)^2) → Fin (k^2),
      ∀ x y z, f x y = f y z → x = y ∧ y = z := by
  let e : (Fin (k * 2) → Bool) ≃ Fin ((2 ^ k)^2) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.pow_mul])
  have hcard : Fintype.card (Option (Fin (k * 2) × Bool)) ≤ Fintype.card (Fin (k^2)) := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_fin, Nat.pow_two]
    have := Nat.mul_le_mul_left k hk
    omega
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨f, hf⟩ := compareBits (Fin (k * 2))
  refine ⟨fun x y => pack (f (e.symm x) (e.symm y)), ?_⟩
  intro x y z h
  obtain ⟨h₁, h₂⟩ := hf _ _ _ (pack.injective h)
  exact ⟨e.symm.injective h₁, e.symm.injective h₂⟩

private theorem towerBound (a : ℕ) : a+1 ≤ tower a := by
  induction a with
  | zero => exact Nat.le_refl 1
  | succ a ih =>
    rw [tower]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self)

/-- After `t` rounds, a label reads a block of length `t*j+1`. Matching labels
one step apart force agreement along the corresponding progression. -/
private theorem rounds {D : A → A → Prop} {j t a : ℕ} (ha : 4 ≤ a)
    (h : Proper D j (tower (a + t))) :
    ∃ f : Word A → ℕ → Fin ((tower a)^2),
      (∀ x y : Word A, ∀ i k : ℕ,
        (∀ d : ℕ, d ≤ t*j → x (i+d) = y (k+d)) → f x i = f y k) ∧
      ∀ n : ℕ, ∀ x : Word A, ∀ i : ℕ, Valid D n x → i+t*j+j < n →
        f x i = f x (i+j) → ∀ l : ℕ, l ≤ t → x (i+l*j) = x (i+l*j+j) := by
  induction t generalizing a with
  | zero =>
    rw [Nat.add_zero] at h
    obtain ⟨c, hc⟩ := h
    have size : Fintype.card (Fin (tower a)) ≤ Fintype.card (Fin ((tower a)^2)) := by
      rw [Fintype.card_fin, Fintype.card_fin]
      exact Nat.le_self_pow (by decide) _
    obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le size
    refine ⟨fun x i => pack (c (x i)), ?_, ?_⟩
    · intro x y i k e
      exact congrArg (fun v => pack (c v)) (e 0 (Nat.zero_le _))
    · intro n x i vx hi he l hl
      have el : l = 0 := by omega
      subst l
      simp only [Nat.zero_mul, Nat.add_zero] at hi ⊢
      apply hc _ _ _ (pack.injective he)
      refine ⟨fun d => x (i+d), ?_, rfl, rfl⟩
      intro d hd
      exact vx (i+d) (by omega)
  | succ t ih =>
    rw [show a+t.succ = a+1+t by omega] at h
    obtain ⟨f, loc, per⟩ := ih (a := a+1) (by omega) h
    obtain ⟨step, hstep⟩ := oneRound (tower a) (by
      have := towerBound a
      omega)
    refine ⟨fun x i => step (f x i) (f x (i+j)), ?_, ?_⟩
    · intro x y i k e
      rw [Nat.succ_mul] at e
      apply congrArg₂ step
      · apply loc
        intro d hd
        exact e d (by omega)
      · apply loc
        intro d hd
        simpa only [Nat.add_assoc] using e (j+d) (by omega)
    · intro n x i vx hi he l hl
      rw [Nat.succ_mul] at hi
      have hc := hstep (f x i) (f x (i+j)) (f x (i+j+j)) he
      cases l with
      | zero => exact per n x i vx (by omega) hc.1 0 (Nat.zero_le _)
      | succ l =>
        rw [Nat.succ_mul, show i+(l*j+j) = i+j+l*j by omega]
        exact per n x (i+j) vx (by omega) hc.2 l (by omega)

/-- Use the labels starting at offsets from `r` through `2*r-1`, so every
residue modulo the gap has a representative. -/
private theorem atGap {D : A → A → Prop} {n r a j : ℕ}
    (ha : 4 ≤ a) (hn : 4*r+1 < n) (hj : 1 ≤ j) (hjr : j ≤ r)
    (h : Proper D j (tower (a + (n-1-4*r)/j))) :
    ∃ c : Word A → Fin r → Fin ((tower a)^2),
      (∀ x y : Word A, (∀ i : ℕ, i < n → x i = y i) → c x = c y) ∧
      ∀ x y : Word A, Valid D n x → c x = c y →
        (∀ i : ℕ, r ≤ i → i+r < n → y i = x (i+j)) →
        ∀ i : ℕ, 5*r ≤ i → i+5*r < n → x i = x (i+j) := by
  let t := (n-1-4*r)/j
  have ht : t*j ≤ n-1-4*r := Nat.div_mul_le_self _ _
  obtain ⟨f, loc, per⟩ := rounds (t := t) ha h
  refine ⟨fun x l => f x (r+l.val), ?_, ?_⟩
  · intro x y e
    funext l
    apply loc
    intro d hd
    exact e _ (by omega)
  · intro x y vx e shift i lo hi
    let l : Fin r := ⟨(i-r)%j, Nat.lt_of_lt_of_le (Nat.mod_lt _ hj) hjr⟩
    let s := r+l.val
    have hs : r ≤ s ∧ s < 2*r := by
      dsimp only [s]
      omega
    have same : f x s = f x (s+j) := by
      have eq : f x s = f y s := congrFun e l
      rw [eq]
      apply loc
      intro d hd
      rw [shift (s+d) (by omega) (by omega), show s+d+j = s+j+d by omega]
    have steps : (i-r)/j ≤ t := Nat.div_le_div_right (by omega)
    have pos : s+(i-r)/j*j = i := by
      change r + (i-r)%j + (i-r)/j*j = i
      rw [Nat.mul_comm ((i-r)/j), Nat.add_assoc, Nat.mod_add_div]
      omega
    have good := per n x s vx (by omega) same _ steps
    rwa [pos] at good

/-- The product of the reduced labels across all gaps detects periodicity
in the middle of a window. The coloring reads only its first `n` symbols. -/
theorem tuples {A : Type} {D : A → A → Prop} {n r a : ℕ}
    (hr : 1 ≤ r) (ha : 4 ≤ a) (hn : 20*r < n)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ r → Proper D j (tower (a + (n-1-4*r)/j))) :
    ∃ c : Word A → Fin (((tower a)^2)^(r*r)),
      (∀ x y : Word A, (∀ i : ℕ, i < n → x i = y i) → c x = c y) ∧
      ∀ x y : Word A, Valid D n x → Valid D n y → c x = c y →
        ∀ j : ℕ, 1 ≤ j → j ≤ r →
          (∀ i : ℕ, r ≤ i → i+r < n → y i = x (i+j)) →
          ∀ i : ℕ, 5*r ≤ i → i+5*r < n → x i = x (i+j) := by
  have room : 4*r+1 < n :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hr (4*r)) (by omega)
  choose f loc per using fun u : Fin r =>
    atGap ha room (j := u.val+1) (by omega) (by omega) (h _ (by omega) (by omega))
  let pack : ((Fin r × Fin r) → Fin ((tower a)^2)) ≃ Fin (((tower a)^2)^(r*r)) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  refine ⟨fun x => pack (fun p => f p.1 x p.2), ?_, ?_⟩
  · intro x y e
    apply congrArg pack
    funext p
    exact congrFun (loc p.1 x y e) p.2
  · intro x y vx _ e j hj hjr shift
    let u : Fin r := ⟨j-1, by omega⟩
    have same : f u x = f u y := by
      funext l
      exact congrFun (pack.injective e) (u, l)
    have eq : u.val+1 = j := by
      change j-1+1 = j
      omega
    have bound := per u x y vx same
    rw [eq] at bound
    exact bound shift

end ShiftGraphs
