import SumRank.TournamentBits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-! # Triangular patterns in a tournament

For every unordered pair the tournament reads a bit at its sorted
address. Unused bits can be left in the sample space. In any feasible
triangular pattern the addresses of the prescribed bits are distinct.
-/

namespace SumRank.Tournament
open Finset
open scoped Classical

abbrev Board (n : ℕ) := Fin n × Fin n → Bool
abbrev Lists (n k : ℕ) := (Fin k → Fin n) × (Fin k → Fin n)
abbrev Position (k : ℕ) := Σ j : Fin k, Fin j.val

variable {n k : ℕ}

def address (x y : Fin n) := if x < y then (x,y) else (y,x)
def direction (x y : Fin n) := decide (x < y)

def arrow (g : Board n) (x y : Fin n) : Prop :=
  x ≠ y ∧ g (address x y) = direction x y

theorem opposite (g : Board n) {x y : Fin n} (ne : x ≠ y) :
    arrow g x y ↔ ¬ arrow g y x := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · simp [arrow,address,direction,lt,lt.not_gt,ne,ne.symm]
  simp [arrow,address,direction,gt,gt.not_gt,ne,ne.symm]

theorem ordered {x y u v : Fin n} (addr : address x y = address u v)
    (dir : direction x y = direction u v) : x = u ∧ y = v := by
  have eq : x < y ↔ u < v := decide_eq_decide.mp dir
  unfold address at addr
  by_cases lt : x < y
  · rw [ite_eq_left lt,ite_eq_left (eq.mp lt)] at addr
    exact Prod.mk.inj addr
  rw [ite_eq_right lt,ite_eq_right (mt eq.mpr lt)] at addr
  exact (Prod.mk.inj addr).symm

def row (p : Position k) : Fin k := ⟨p.2.val,p.2.isLt.trans p.1.isLt⟩

def rowsOK (w : Lists n k) : Prop := Function.Injective w.1 ∧ Function.Injective w.2
def key (w : Lists n k) (p : Position k) := address (w.1 (row p)) (w.2 p.1)
def bit (w : Lists n k) (p : Position k) := direction (w.1 (row p)) (w.2 p.1)

private theorem position_eq {p q : Position k} (r : row p = row q) (s : p.1 = q.1) : p = q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  change i = j at s
  subst j
  have eq : a = b := Fin.ext (congrArg (fun z : Fin k => z.val) r)
  rw [eq]

private theorem distinct (g : Board n) (w : Lists n k) (ok : rowsOK w)
    (matchBit : ∀ p, g (key w p) = bit w p) : Function.Injective (key w) := by
  intro p q e
  have dir := (matchBit p).symm.trans ((congrArg g e).trans (matchBit q))
  obtain ⟨r,s⟩ := ordered e dir
  exact position_eq (ok.1 r) (ok.2 s)

theorem positions (m : ℕ) :
    Fintype.card (Position (4*m+1)) = m*((4*m+1)+(4*m+1)) := by
  unfold Position
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

theorem count (m : ℕ) :
    Fintype.card (Lists (2^m) (4*m+1)) = 2^Fintype.card (Position (4*m+1)) := by
  simp only [Lists,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add,← pow_mul]
  rw [positions,← Nat.mul_add]

/-- The triangular pattern would require exactly as many bits as needed
to record arbitrary ordered lists. Repeated rows are forbidden, giving
the strict inequality in the counting argument. -/
theorem avoid (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : Board (2^m), ∀ a b : Fin (4*m+1) → Fin (2^m),
      Function.Injective a → Function.Injective b →
      ¬ ∀ i j, i < j → arrow g (a i) (b j) := by
  have missing : ∃ w : Lists (2^m) (4*m+1), ¬ rowsOK w := by
    let x : Fin (2^m) := ⟨0,Nat.two_pow_pos _⟩
    let i : Fin (4*m+1) := ⟨0,by omega⟩
    let j : Fin (4*m+1) := ⟨1,by omega⟩
    refine ⟨(fun _ => x,fun _ => x),fun ok => ?_⟩
    have e : i = j := ok.1 rfl
    exact Nat.zero_ne_one (congrArg Fin.val e)
  obtain ⟨g,h⟩ := avoid_pattern rowsOK missing key bit (count m) distinct
  refine ⟨g,fun a b ha hb tri => h (a,b) ⟨ha,hb⟩ ?_⟩
  intro p
  exact (tri (row p) p.1 p.2.isLt).2

end SumRank.Tournament
