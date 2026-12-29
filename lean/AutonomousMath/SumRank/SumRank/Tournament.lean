import SumRank.Swap
import SumRank.TournamentOrder
import SumRank.TournamentCount
import Mathlib.Order.Fin.Basic

/-! # An exponential lower bound from tournaments -/

namespace SumRank
open Finset
open scoped Classical
noncomputable section

namespace Tournament
variable {n k r : ℕ} {g : Board n}

/-- Negative entries in exactly one direction of each pair. -/
def matrix (g : Board n) (i j : Fin n) : ℝ := if arrow g i j then -1 else 0

theorem values (g : Board n) (i j : Fin n) : matrix g i j = 0 ∨ matrix g i j = -1 := by
  unfold matrix
  split <;> simp

theorem diag (g : Board n) (i : Fin n) : matrix g i i = 0 := by
  simp [matrix,arrow]

theorem pair (g : Board n) {i j : Fin n} (ne : i ≠ j) :
    matrix g i j + matrix g j i = -1 := by
  unfold matrix
  rw [opposite g ne]
  by_cases h : arrow g j i <;> simp [h]

theorem full (g : Board n) :
    Gap (fun i j => matrix g i j + matrix g j i) 0 := by
  intro p hp
  apply sub_pos.mpr
  apply sum_lt_sum
  · intro i _
    by_cases e : i = p i
    · rw [← e]
    simp only [pair g e,diag]
    norm_num
  have ex : ∃ i, i ≠ p i := by
    by_contra! eq
    exact hp (Equiv.Perm.ext fun i => (eq i).symm)
  obtain ⟨i,ne⟩ := ex
  refine ⟨i,mem_univ _,?_⟩
  simp only [pair g ne,diag]
  norm_num

private theorem injective_lists {a b : Fin r → Fin n}
    (good : Gap (fun i j => matrix g (a i) (b j)) 0) :
    Function.Injective a ∧ Function.Injective b := by
  constructor
  · intro i j eq
    by_contra ne
    have gain := good.swap ne
    simp only [loss,eq] at gain
    linarith
  intro i j eq
  by_contra ne
  have gain := good.swap ne
  simp only [loss,eq] at gain
  linarith

theorem small (avoid : ∀ a b : Fin k → Fin n, Function.Injective a → Function.Injective b →
    ¬ ∀ i j, i < j → arrow g (a i) (b j)) (size : k ≤ r) : ¬ Minor (matrix g) r 0 := by
  rintro ⟨a,b,good⟩
  obtain ⟨ha,hb⟩ := injective_lists good
  obtain ⟨p,hp,lt⟩ := good.triangular
  let s := Fin.castLEOrderEmb size
  apply avoid (a ∘ p ∘ s) (b ∘ p ∘ s) (ha.comp (hp.comp s.injective))
    (hb.comp (hp.comp s.injective))
  intro i j ij
  have bound := lt _ _ (s.strictMono ij)
  change matrix g (a (p (s i))) (b (p (s j))) < matrix g (a (p (s i))) (b (p (s i))) at bound
  by_contra no
  change ¬ arrow g (a (p (s i))) (b (p (s j))) at no
  rw [matrix,ite_eq_right no] at bound
  rcases values g (a (p (s i))) (b (p (s i))) with eq|eq <;> linarith only [eq,bound]

end Tournament

theorem tournament_all (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : Fin (2^m) → Fin (2^m) → ℝ,
      (∀ i j, A i j = 0 ∨ A i j = -1) ∧
      (∀ r, 4*m < r → ¬ Minor A r 0) ∧ Gap (fun i j => A i j + A j i) 0 := by
  obtain ⟨g,h⟩ := Tournament.avoid m hm
  exact ⟨Tournament.matrix g,Tournament.values g,fun _ hr => Tournament.small h hr,
    Tournament.full g⟩

/-- There is a matrix with entries 0 and −1 of order 2^m and tropical rank at most 4m,
while its sum with its transpose has full tropical rank. -/
theorem tournament (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : Fin (2^m) → Fin (2^m) → ℝ,
      (∀ i j, A i j = 0 ∨ A i j = -1) ∧
      ¬ Minor A (4*m+1) 0 ∧ Gap (fun i j => A i j + A j i) 0 := by
  obtain ⟨A,r,small,full⟩ := tournament_all m hm
  exact ⟨A,r,small _ (Nat.lt_succ_self _),full⟩

end
end SumRank
