import DeckOne.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The book bound of Edwards, via the triangle count of Bollobás and Nikiforov. -/
namespace DeckOne
open Finset
open scoped Classical
noncomputable section

def links (V : Type) [Fintype V] : Finset (Sym2 V) :=
  univ.filter fun e => ¬ e.IsDiag

namespace Book

variable {V : Type} [Fintype V] (U : Finset (Sym2 V))

def A (x y : V) : ℕ := if s(x,y) ∈ U then 1 else 0

omit [Fintype V] in
lemma sym (x y : V) : A U x y = A U y x := by
  unfold A
  rw [Sym2.eq_swap (a := x)]

def d (x : V) := ∑ y, A U x y

def c (x y : V) := ∑ z, A U x z * A U y z

/-- Number of vertices adjacent to both endpoints or to neither. -/
def w (x y : V) := ∑ z, if A U x z = A U y z then 1 else (0 : ℕ)

/-- Sum over oriented edges. -/
def W (f : V → V → ℕ) := ∑ x, ∑ y, A U x y * f x y

lemma orientations (x y : V) (h : x ≠ y) :
    (∑ a : V, ∑ b : V, if s(a,b) = s(x,y) then 1 else (0 : ℕ)) = 2 := by
  have hh (a b : V) :
      (if s(a,b) = s(x,y) then 1 else (0 : ℕ)) =
        (if a = x then (if b = y then 1 else 0) else 0) +
        (if a = y then (if b = x then 1 else 0) else 0) := by
    by_cases ha : a = x
    · subst a
      simp [h]
    simp [ha, ← ite_and]
  simp_rw [hh, sum_add_distrib]
  rw [sum_comm, sum_comm (f := fun a b => if a = y then (if b = x then (1 : ℕ) else 0) else 0)]
  simp

lemma degree_sum (hu : U ⊆ links V) :
    (∑ x, d U x) = 2 * U.card := by
  have ha (a b : V) : A U a b = ∑ e ∈ U, if s(a,b) = e then 1 else 0 := by
    simp [A]
  unfold d
  simp_rw [ha]
  calc
    _ = ∑ e ∈ U, ∑ a : V, ∑ b : V, if s(a,b) = e then 1 else (0 : ℕ) := by
      rw [sum_comm (s := U)]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = ∑ _e ∈ U, (2 : ℕ) := by
      apply sum_congr rfl
      intro e
      induction e using Sym2.ind with
      | _ x y =>
        intro he
        exact orientations x y (fun hh => (mem_filter.mp (hu he)).2 (Sym2.mk_isDiag_iff.mpr hh))
    _ = _ := by simp [mul_comm]

lemma balance (x y : V) :
    d U x + d U y + w U x y = Fintype.card V + 2 * c U x y := by
  have hn : Fintype.card V = ∑ _z : V, (1 : ℕ) := by simp
  unfold d w c
  rw [hn, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  unfold A
  split_ifs <;> simp_all

lemma W_const (k : ℕ) : W U (fun _ _ => k) = (∑ x, d U x) * k := by
  simp only [W, d, sum_mul]

lemma W_add (f g : V → V → ℕ) :
    W U (fun x y => f x y + g x y) = W U f + W U g := by
  simp only [W, mul_add, sum_add_distrib]

lemma W_mul (k : ℕ) (f : V → V → ℕ) :
    W U (fun x y => k * f x y) = k * W U f := by
  simp only [W, mul_sum, mul_left_comm k]

lemma W_d : W U (fun x _ => d U x) = ∑ x, d U x ^ 2 := by
  simp only [W, ← sum_mul, sq, d]

lemma W_d' : W U (fun _ y => d U y) = ∑ y, d U y ^ 2 := by
  rw [← W_d U]
  unfold W
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [sym U y x]

lemma W_balance : (∑ x, d U x ^ 2) + (∑ x, d U x ^ 2) + W U (w U) =
    (∑ x, d U x) * Fintype.card V + 2 * W U (c U) := by
  have h := congrArg (W U) (show
      (fun x y => d U x + d U y + w U x y) =
      (fun x y => Fintype.card V + 2 * c U x y) from funext fun x => funext (balance U x))
  rw [W_add, W_add, W_add, W_const, W_mul, W_d, W_d'] at h
  exact h

lemma dense (hu : U ⊆ links V) (hm : Fintype.card V ^ 2 / 4 < U.card) :
    W U (w U) < 2 * W U (c U) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℕ)) (d U)
  simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at hcs
  have hn := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp hm
  have h1 : Fintype.card V ^ 2 < 2 * ∑ x, d U x := by
    rw [degree_sum U hu]
    omega
  have h2 := Nat.mul_lt_mul_of_pos_left h1
    (show 0 < ∑ x, d U x by omega)
  have h3 : (∑ x, d U x) * Fintype.card V < (∑ x, d U x ^ 2) + (∑ x, d U x ^ 2) := by
    apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card V)
    nlinarith only [hcs, h2]
  have hb := W_balance U
  omega

/-- Among three adjacency indicators, at least two coincide. -/
lemma cover (x y z : V) :
    Fintype.card V ≤ w U x y + w U y z + w U z x := by
  have hn : Fintype.card V = ∑ _v : V, (1 : ℕ) := by simp
  unfold w
  rw [hn, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  unfold A
  by_cases hx : s(x,v) ∈ U <;> by_cases hy : s(y,v) ∈ U <;>
    by_cases hz : s(z,v) ∈ U <;> simp [hx, hy, hz]

/-- Sum over ordered triangles. -/
def T (f : V → V → V → ℕ) :=
  ∑ x, ∑ y, ∑ z, A U x y * (A U x z * A U y z) * f x y z

lemma rotate (f : V → V → V → ℕ) :
    T U (fun x y z => f y z x) = T U f := by
  unfold T
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  rw [sym U y x, sym U z x]
  dsimp only
  ac_rfl

lemma side (f : V → V → ℕ) :
    T U (fun x y _ => f x y) = W U (fun x y => c U x y * f x y) := by
  simp only [T, W, c, sum_mul, mul_sum, mul_assoc]

lemma T_add (f g : V → V → V → ℕ) :
    T U (fun x y z => f x y z + g x y z) = T U f + T U g := by
  simp only [T, mul_add, sum_add_distrib]

lemma triple :
    Fintype.card V * W U (c U) ≤ 3 * W U (fun x y => c U x y * w U x y) := by
  have h : T U (fun _ _ _ => Fintype.card V) ≤
      T U (fun x y z => w U x y + w U y z + w U z x) := by
    unfold T
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    exact Nat.mul_le_mul_left _ (cover U x y z)
  have h1 := rotate U (fun x y _ => w U x y)
  have h2 := rotate U (fun _ y z => w U y z)
  have h0 : T U (fun _ _ _ => Fintype.card V) = Fintype.card V * W U (c U) := by
    rw [side U (fun _ _ => Fintype.card V), ← W_mul]
    exact congrArg (W U) (funext fun x => funext fun y => Nat.mul_comm _ _)
  rw [h0, T_add, T_add, h2, h1, side] at h
  omega

lemma book (hu : U ⊆ links V) (hm : Fintype.card V ^ 2 / 4 < U.card) :
    ∃ x y : V, s(x,y) ∈ U ∧ Fintype.card V / 6 ≤ c U x y := by
  by_contra! h
  have hb : 6 * W U (fun x y => c U x y * w U x y) ≤ Fintype.card V * W U (w U) := by
    rw [← W_mul, ← W_mul]
    unfold W
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases he : s(x,y) ∈ U
    · have hle : 6 * c U x y ≤ Fintype.card V := by
        have hh := h x y he
        omega
      dsimp only
      rw [← mul_assoc 6]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
    simp [A, he]
  have hn : 0 < Fintype.card V := by
    obtain ⟨e, _⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    exact Sym2.ind (f := fun _ => 0 < Fintype.card V)
      (fun x _ => Fintype.card_pos_iff.mpr ⟨x⟩) e
  have hs := Nat.mul_lt_mul_of_pos_left (dense U hu hm) hn
  rw [mul_left_comm (Fintype.card V) 2] at hs
  have ht := triple U
  omega

end Book

theorem rich_triangle (V : Type) [Fintype V] :
    Rich triangle (links V) (Fintype.card V ^ 2 / 4) (Fintype.card V / 6) := by
  intro U hu hm
  obtain ⟨x, y, he, hc⟩ := Book.book U hu hm
  refine ⟨s(x,y), he, hc.trans ?_⟩
  have hne {a b : V} (h : s(a,b) ∈ U) : a ≠ b :=
    fun hh => (mem_filter.mp (hu h)).2 (Sym2.mk_isDiag_iff.mpr hh)
  have heq : Book.c U x y = (univ.filter fun z => s(x,z) ∈ U ∧ s(y,z) ∈ U).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro z _
    by_cases hx : s(x,z) ∈ U <;> by_cases hy : s(y,z) ∈ U <;> simp [Book.A, hx, hy]
  rw [heq]
  apply card_le_card_of_injOn (fun z => s(x,z))
  · intro z hz
    obtain ⟨hx, hy⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨hx, s(y,z), hy, x, y, z, hne he, hne hx, hne hy, rfl, rfl, rfl⟩
  · intro z _ z' _ h
    exact (Sym2.mkEmbedding x).injective h

end
end DeckOne
