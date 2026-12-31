import DeckOne.MatrixDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A transfer between two columns of a binary matrix, with the marked row retained. -/
namespace DeckOne.Margins
open Finset

variable {m k : ℕ} {f : Fin m → ℕ} {B : Board m} {i j r : Fin m}

def rows (m k : ℕ) : Finset (Board m) :=
  Fintype.piFinset fun _ => powersetCard k univ

lemma mem_rows : B ∈ rows m k ↔ ∀ x, (B x).card = k := by
  simp [rows, Fintype.mem_piFinset]

lemma rows_card : (rows m k).card = (m.choose k)^m := by
  simp [rows]

def col (B : Board m) (i : Fin m) := univ.filter fun r => i ∈ B r

@[simp] lemma mem_col : r ∈ col B i ↔ i ∈ B r := by simp [col]

def margin (B : Board m) (i : Fin m) := (col B i).card

def fiber (k : ℕ) (f : Fin m → ℕ) :=
  (rows m k).filter fun B => margin B = f

lemma total (h : B ∈ rows m k) : ∑ i, margin B i = m * k := by
  have hrow (r : Fin m) : (univ.filter fun i => i ∈ B r).card = k := by
    simpa using mem_rows.mp h r
  unfold margin col
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, hrow]
  simp

def shift (i j : Fin m) (f : Fin m → ℕ) (y : Fin m) : ℕ :=
  if y = i then f y - 1 else if y = j then f y + 1 else f y

def move (i j : Fin m) (B : Board m) (r : Fin m) : Board m :=
  fun x => if x = r then insert j ((B r).erase i) else B x

lemma undo (hi : i ∈ B r) (hj : j ∉ B r) :
    move j i (move i j B r) r = B := by
  have h : j ∉ (B r).erase i := fun h => hj (mem_erase.mp h).2
  funext x
  by_cases hx : x = r
  · subst x
    simp only [move, ite_true, erase_insert h, insert_erase hi]
  simp [move, hx]

lemma move_rows (h : B ∈ rows m k) (hi : i ∈ B r) (hj : j ∉ B r) :
    move i j B r ∈ rows m k := by
  have h' : j ∉ (B r).erase i := fun ha => hj (mem_erase.mp ha).2
  rw [mem_rows] at h ⊢
  intro x
  by_cases hx : x = r
  · subst x
    simp only [move, ite_true, card_insert_of_notMem h', card_erase_of_mem hi]
    have hp := card_pos.mpr (show (B r).Nonempty from ⟨i, hi⟩)
    have := h r
    omega
  simp [move, hx, h]

lemma move_col_i (hij : i ≠ j) :
    col (move i j B r) i = (col B i).erase r := by
  ext x
  by_cases hx : x = r <;> simp [move, hx, hij]

lemma move_col_j : col (move i j B r) j = insert r (col B j) := by
  ext x
  by_cases hx : x = r <;> simp [move, hx]

lemma move_col_else {y : Fin m} (hi : y ≠ i) (hj : y ≠ j) :
    col (move i j B r) y = col B y := by
  ext x
  by_cases hx : x = r <;> simp [move, hx, hi, hj]

lemma move_margin (hi : i ∈ B r) (hj : j ∉ B r) :
    margin (move i j B r) = shift i j (margin B) := by
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  funext y
  unfold margin shift
  by_cases hy : y = i
  · subst y
    rw [ite_eq_left rfl, move_col_i hij, card_erase_of_mem (mem_col.mpr hi)]
  rw [ite_eq_right hy]
  by_cases hz : y = j
  · subst y
    rw [ite_eq_left rfl, move_col_j, card_insert_of_notMem (mt mem_col.mp hj)]
  rw [ite_eq_right hz, move_col_else hy hz]

def overlap (i j : Fin m) (B : Board m) := (col B i ∩ col B j).card

lemma move_overlap (hi : i ∈ B r) (hj : j ∉ B r) :
    overlap i j (move i j B r) = overlap i j B := by
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  unfold overlap
  rw [move_col_i hij, move_col_j]
  congr 1
  ext x
  by_cases hx : x = r <;> simp [hx, hj]

end DeckOne.Margins
