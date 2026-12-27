import R013Bridge
import R013Flow
import R013Windows
namespace P14
open Windows
theorem residual (M A : Finset Pt) (p : Pt) (h : ∀ q ∈ A, four M q) :
    (if p ∈ M ∧ board M p &&& 4095 = 0 then 22 else 0 : ℤ) ≤
      bal M A p - div (west M) (north M) p := by
  have w := window _ (board_lt M p)
  unfold localOK at w
  dsimp only at w
  rw [center] at w
  unfold div
  rw [east_eq, south_eq]
  unfold bal west north
  by_cases hp : p ∈ M
  · have bound := g_total M A p h
    simp only [hp,decide_true,ite_true,true_and,decide_eq_true_eq] at w ⊢
    rw [counts_eq _ (board_lt M p)] at w
    by_cases he : board M p &&& 4095 = 0 <;> simp only [he,ite_true,ite_false] at w ⊢ <;> omega
  · simp only [hp,decide_false,Bool.false_eq_true,ite_false,false_and,decide_eq_true_eq] at w ⊢
    omega

theorem strictAll (M A : Finset Pt) (hm : M.Nonempty) (h : ∀ p ∈ A, four M p) :
    2*A.card < 3*M.card := by
  obtain ⟨U, hu⟩ := support M
  refine strict M A U (west M) (north M) hm h hu ?_ ?_
  · intro p
    have := residual M A p h
    split at this <;> omega
  · intro p hp first
    have := residual M A p h
    simp only [hp, first_empty M p first, and_self, ite_true] at this
    exact this
#print axioms strictAll
end P14
