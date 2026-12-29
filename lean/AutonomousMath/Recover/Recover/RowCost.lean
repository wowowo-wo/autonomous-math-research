import Recover.RowLoss

/-! # Learning a row with a random stopping time -/
namespace Recover
open Finset Real
open scoped Classical

variable {X : Type} [Fintype X] {U S : Domain X} {P : Goal X} {D : ℕ} {x : X}

abbrev Guesses (X : Type) (t : ℕ) := Fin t → X → ℝ

noncomputable def total {t} (d : Table X) (x : X) (V : Guesses X t) :=
  ∑ i, err d x (V i)

def insertRow {t} (v : X → ℝ) (V : Guesses X t) : Guesses X (t+1) := Fin.cons v V

theorem total_more {t} (d : Table X) (x : X) (V : Guesses X t) (v : X → ℝ) :
    total d x (insertRow v V) = total d x V + err d x v := by
  simp [total, insertRow, Fin.sum_univ_succ, add_comm]

noncomputable def premium (n : ℝ) (D : ℕ) (α E m : ℝ) :=
  α * (2*n/D) * (1 + rowExp E m n)

theorem premium_pos {n α : ℝ} (hn : 0 < n) (ha : 0 ≤ α) (D : ℕ) (E m : ℝ) :
    0 ≤ premium n D α E m := by
  unfold premium rowExp
  positivity

theorem premium_avg (hn : 0 < (Fintype.card X:ℝ)) {a : ℝ} (ha : 0 ≤ a)
    (d : Table X) (x : X) (v : X → ℝ) (E m : ℝ) (D : ℕ) :
    ∑ y, premium (Fintype.card X) D a (E + err d x v) (m + loss d x v y) ≤
    Fintype.card X * premium (Fintype.card X) D a E m := by
  have h : 0 ≤ a * (2*(Fintype.card X:ℝ)/D) := by positivity
  unfold premium
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_left_comm
    (Fintype.card X:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [row_sum d x v E m hn]) h

def ContinueRow (p : Predictor U P D) (x : X) (B a : Bill X) (S : Domain X) : Prop :=
  ∀ T, T ⊆ S → ∀ v : X → ℝ, Plan P T
    (fun d => B d + 100*p.funds T d + a d * err d x v)

noncomputable def rcost (p : Predictor U P D) (x : X) (B a : Bill X)
    (S : Domain X) {t : ℕ} (V : Guesses X t) (m : ℕ) (d : Table X) :=
  B d + 100*p.funds S d + (D*(1+m)-t : ℕ) +
    premium (Fintype.card X) D (a d) (total d x V) m

theorem commit_row {t m : ℕ} (p : Predictor U P D) (V : Guesses X t)
    {B a : Bill X} (h : ContinueRow p x B a S) (ha : ∀ d ∈ S, 0 ≤ a d)
    (hn : 0 < (Fintype.card X:ℝ)) (hd : 0 < D) (ht : t = D*(1+m)) :
    Plan P S (rcost p x B a S V m) := by
  have tpos : 0 < t := ht ▸ Nat.mul_pos hd (by omega)
  let z : Fin t := ⟨0,tpos⟩
  refine .uniform (univ : Finset (Fin t)) ⟨z,mem_univ _⟩ _
    (fun i _ => h S (Set.Subset.refl _) (V i)) ?_
  intro d hd'
  have l := mul_le_mul_of_nonneg_left
    (stop_loss (E := total d x V) hn hd ht) (ha d hd')
  unfold rcost premium
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [show D * (1+m) - t = 0 by omega, Nat.cast_zero, add_zero]
  unfold total at *
  linarith

omit [Fintype X] in
theorem repr_ask {y : X} {d e : Table X} (he : e ∈ ask S x y d) :
    ask S x y e = ask S x y d := by
  ext
  simp [ask,he.2]

end Recover
