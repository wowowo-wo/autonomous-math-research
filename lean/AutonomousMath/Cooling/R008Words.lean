import Std
namespace Cooling
inductive Block where | S | D
open Block

def size : List Block → Nat
  | [] => 0
  | S :: w => 1 + size w
  | D :: w => 2 + size w

def loss : List Block → Nat
  | [] => 0
  | S :: w => loss w
  | [D] => 0
  | D :: D :: w => 1 + loss w
  | [D,S] => 0
  | D :: S :: x :: w => 1 + loss (x :: w)

theorem basic : ∀ w, 3 * loss w ≤ size w
  | [] => by decide
  | S :: w => by have := basic w; simp only [size, loss]; omega
  | [D] => by decide
  | D :: D :: w => by have := basic w; simp only [size, loss]; omega
  | [D,S] => by decide
  | D :: S :: x :: w => by have := basic (x :: w); simp only [size, loss]; omega

theorem strict : ∀ x w, 3 * loss (x :: w) + 1 ≤ size (x :: w)
  | S, w => by have := basic w; simp only [size, loss]; omega
  | D, [] => by decide
  | D, D :: w => by have := basic w; simp only [size, loss]; omega
  | D, [S] => by decide
  | D, S :: x :: w => by have := strict x w; simp only [size, loss]; omega

theorem suffixSD : ∀ w, 3 * loss (w ++ [S,D]) + 2 ≤ size (w ++ [S,D])
  | [] => by decide
  | S :: w => by have := suffixSD w; simp only [List.cons_append, size, loss]; omega
  | [D] => by decide
  | D :: D :: w => by have := suffixSD w; simp only [List.cons_append, size, loss]; omega
  | [D,S] => by decide
  | D :: S :: x :: w => by
    have := suffixSD (x :: w)
    simp only [List.cons_append, size, loss] at *
    omega

theorem revSize (w : List Block) : size w.reverse = size w := by
  have app : ∀ u v, size (u ++ v) = size u + size v := by
    intro u v
    induction u with
    | nil => simp [size]
    | cons x xs ih => cases x <;> simp [size, ih, Nat.add_assoc]
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [app, size, ih, Nat.add_comm]

theorem eitherWay : ∀ w, size w = 0 ∨ size w = 1 ∨ size w = 4 ∨
    3 * min (loss w) (loss w.reverse) + 2 ≤ size w
  | [] => by decide
  | [S] => by decide
  | S :: x :: w => by
    have := strict x w
    have h := Nat.min_le_left (loss (S :: x :: w)) (loss (S :: x :: w).reverse)
    simp only [size, loss] at *
    omega
  | [D] => by decide
  | [D,D] => by decide
  | D :: D :: x :: w => by
    have := strict x w
    have h := Nat.min_le_left (loss (D :: D :: x :: w)) (loss (D :: D :: x :: w).reverse)
    simp only [size, loss] at *
    omega
  | D :: S :: w => by
    have h : 3 * loss (D :: S :: w).reverse + 2 ≤ size (D :: S :: w) := by
      rw [← revSize (D :: S :: w)]
      simpa using suffixSD w.reverse
    have := Nat.min_le_right (loss (D :: S :: w)) (loss (D :: S :: w).reverse)
    omega

theorem cap (w : List Block) (n : Nat) (hn : 2 ≤ n)
    (fwd : size w ≤ n + loss w) (bwd : size w ≤ n + loss w.reverse) :
    size w + 1 ≤ 3*n/2 + (if n = 3 then 1 else 0) := by
  have := eitherWay w
  have := basic w
  split <;> omega

#print axioms cap
end Cooling
