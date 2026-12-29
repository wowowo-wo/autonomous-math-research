import IntervalLink.Move
import IntervalLink.Shifts

/-! # Separating the scales in a short displacement -/
namespace IntervalLink.Word
open Finset

variable {L d M : ℕ} {x y u v : Word L d M} {a : Fin (2*d) → ℕ}
  {l : Fin L} {s : Fin (2*d)} {z : Coeff L d}

def base (d : ℕ) : ℕ := 3^(2*d+1)
def extra (s : Fin (2*d)) : ℕ := 3^(2*d - s.val)
def price (l : Fin L) (s : Fin (2*d)) : ℕ := 4^l.val * (base d + extra s)
def cap (L d : ℕ) : ℕ := 4^(L+2) * base d

theorem base_pos : 0 < base d := Nat.pow_pos (by decide)
theorem price_pos (l : Fin L) (s : Fin (2*d)) : 0 < price l s :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.add_pos_left base_pos _)

theorem extra_lt (s : Fin (2*d)) : 2 * extra s < base d := by
  unfold base extra
  rw [pow_succ]
  have h : 3^(2*d - s.val) ≤ (3:ℕ)^(2*d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have : 0 < (3:ℕ)^(2*d) := Nat.pow_pos (by decide)
  omega

theorem extra_gap {t : Fin (2*d)} (h : t < s) : 2 * extra s < extra t := by
  have b : (3:ℕ)^(2*d - s.val + 1) ≤ 3^(2*d - t.val) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at b
  have : 0 < (3:ℕ)^(2*d - s.val) := Nat.pow_pos (by decide)
  unfold extra
  omega

theorem short_price (l : Fin L) (s : Fin (2*d)) :
    2 * price l s < 4^(l.val+1) * base d := by
  unfold price
  rw [pow_succ, mul_assoc, mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left (by have := extra_lt s; omega) (Nat.pow_pos (by decide))

theorem short_cap (l : Fin L) (s : Fin (2*d)) : 2 * price l s < cap L d :=
  (short_price l s).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem letter_prefix (h : Diff a x y (unitStep l s)) :
    ∀ i < l, x.letter i = y.letter i := by
  intro i hi
  have hk := h.key i
  have ho := h.off i
  simp only [unitStep,hi.ne, ite_false, zero_mul, Finset.sum_const_zero] at hk ho
  simp only [letter,toLex.injective.eq_iff, Prod.mk.injEq]
  omega

theorem key_step (h : Diff a x y (unitStep l s)) :
    (y.key l : ℤ) - x.key l = s.val + 1 := by
  simpa [unitStep,ite_mul] using h.key l

theorem step_lt (h : Diff a x y (unitStep l s)) : x < y := by
  refine lt_iff.mpr (.inl ⟨l,letter_prefix h,?_⟩)
  rw [letter,letter, Prod.Lex.toLex_lt_toLex]
  left
  have := key_step h
  dsimp
  omega

theorem early_zero (ha : Independent (4^(L+2)) a)
    (h : Diff a x y (unitStep l s)) (hu : u ∈ Set.Icc x y) (hv : v ∈ Set.Icc x y)
    (g : Diff a u v z) (b : ∀ i, bill price z i ≤ 2 * price l s) (i : Fin L) (hi : i < l) :
    ∀ j, z i j = 0 := by
  have ho : u.off i = v.off i := congrArg Prod.snd (toLex.injective
    (((between hu (letter_prefix h)) i hi).symm.trans ((between hv (letter_prefix h)) i hi)))
  apply ha
  · have e : (∑ j, (z i j).natAbs) * base d ≤ 4^(L+2) * base d := by
      rw [sum_mul]
      refine le_trans ?_ ((b i).trans (short_cap l s).le)
      refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    have t := Nat.le_of_mul_le_mul_right e base_pos
    have r := Int.ofNat_le.mpr t
    simpa using r
  · rw [← g.off,ho,sub_self]

theorem late_zero (b : ∀ i, bill price z i ≤ 2 * price l s) (i : Fin L) (hi : l < i) :
    ∀ j, z i j = 0 := by
  intro j
  by_contra h
  have m : 4^(l.val+1) * base d ≤ price i j :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_add_right _ _)
  refine (short_price l s).not_ge (m.trans (le_trans ?_ (b i)))
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr h)).trans
    (single_le_sum (f := fun t => (z i t).natAbs * price i t)
      (fun _ _ => Nat.zero_le _) (mem_univ j))

end IntervalLink.Word
