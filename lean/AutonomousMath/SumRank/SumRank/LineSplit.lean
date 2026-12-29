import SumRank.LineDirect
import Mathlib.Data.Fintype.EquivFin

/-! # Two distant levels force every arrow to cross

No triangle inequality is used. The total of the absolute changes
possible in the first coordinate gives a convenient finite threshold
for choosing the two levels in the second.
-/

namespace SumRank
noncomputable section
open Finset
open scoped Classical

def Unbounded {Y : Type*} (e : Y → Y → ℝ) : Prop := ∀ M : ℝ, ∃ s t, M < e s t

namespace Line
variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ} {n : ℕ} {B : ℝ}

private def value (d : X → X → ℝ) (x : Paired n → X) (p : Equiv.Perm (Paired n)) : ℝ :=
  ∑ i, d (x i) (x (p i))

private def budget (d : X → X → ℝ) (x : Paired n → X) : ℝ :=
  ∑ i, ∑ j, |d (x i) (x j) - d (x i) (x (reversal n i))|

private theorem bound (d : X → X → ℝ) (x : Paired n → X) (p : Equiv.Perm (Paired n)) :
    value d x p - value d x (reversal n) ≤ budget d x := by
  unfold value budget
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  exact single_le_sum (f := fun j => |d (x i) (x j) - d (x i) (x (reversal n i))|)
    (fun _ _ => abs_nonneg _) (mem_univ (p i))

private def levels (n : ℕ) (s t : Y) : Paired n → Y :=
  Sum.elim (fun _ => s) (fun _ => t)

private theorem separated (h : JL (sumDist d e) n B) (sym : ∀ s t, e s t = e t s)
    (zero : ∀ s, e s s = 0) (large : Unbounded e) (x : Paired n → X) :
    ∃ (p : Equiv.Perm (Paired n)) (y : Paired n → Y), p ≠ reversal n ∧
      (∀ i, y i ≠ y (p i)) ∧ (∀ i j, y (.inl i) = y (.inl j)) ∧
      (∀ i j, y (.inr i) = y (.inr j)) ∧
      value d x (reversal n) ≤ value d x p + B := by
  obtain ⟨s,t,far⟩ := large (max 0 (B + budget d x))
  have pos : 0 < e s t := (le_max_left _ _).trans_lt far
  have gt := (le_max_right _ _).trans_lt far
  let y := levels n s t
  obtain ⟨p,ne,cost⟩ := h (fun i => (x i,y i))
  simp only [sumDist,sum_add_distrib] at cost
  change value d x (reversal n) + value e y (reversal n) ≤
    value d x p + value e y p + B at cost
  let loss (i) := e (y i) (y (reversal n i)) - e (y i) (y (p i))
  have rev (i) : e (y i) (y (reversal n i)) = e s t := by
    cases i
    · rfl
    exact sym _ _
  have nn (i) : 0 ≤ loss i := by
    unfold loss
    rw [rev,sub_nonneg]
    cases i with
    | inl i =>
      cases p (.inl i) with
      | inl => exact (zero s).trans_le pos.le
      | inr => exact le_rfl
    | inr i =>
      cases p (.inr i) with
      | inl => exact (sym t s).le
      | inr => exact (zero t).trans_le pos.le
  have diff : ∑ i, loss i = value e y (reversal n) - value e y p := sum_sub_distrib _ _
  refine ⟨p,y,ne,?_,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · intro i eq
    have high : loss i = e s t := by
      unfold loss
      rw [rev,← eq,zero,sub_zero]
    have one : loss i ≤ ∑ j, loss j := single_le_sum (fun j _ => nn j) (mem_univ _)
    linarith only [gt,cost,diff,bound d x p,one,high]
  have all : 0 ≤ ∑ i, loss i := sum_nonneg (fun i _ => nn i)
  linarith only [cost,diff,all]

private theorem lift {I J : Type} [Finite I] {f : I → J}
    (g : I → J) (g_inj : Function.Injective g) (ex : ∀ i, ∃ j, g i = f j) :
    ∃ p : Equiv.Perm I, ∀ i, g i = f (p i) := by
  choose p eq using ex
  have pinj : Function.Injective p := by
    intro i j h
    apply g_inj
    rw [eq,eq,h]
  exact ⟨Equiv.ofBijective p ⟨pinj,Finite.surjective_of_injective pinj⟩,eq⟩

/-- The two assignments are competitors for the two opposite directions. -/
theorem split (h : JL (sumDist d e) n B) (sym : ∀ s t, e s t = e t s)
    (zero : ∀ s, e s s = 0) (large : Unbounded e) (a b : Fin n → X) :
    ∃ p q : Equiv.Perm (Fin n), (p ≠ 1 ∨ q ≠ 1) ∧
      (∑ i, d (a i) (b i)) + (∑ i, d (b i) (a i)) ≤
      (∑ i, d (a i) (b (p i))) + (∑ i, d (b i) (a (q i))) + B := by
  let x : Paired n → X := Sum.elim a b
  obtain ⟨f,y,ne,cross,left,right,cost⟩ := separated h sym zero large x
  have out (i : Fin n) : ∃ j, f (.inl i) = .inr j := by
    cases eq : f (.inl i) with
    | inr j => exact ⟨j,rfl⟩
    | inl j => exact (cross _ ((left i j).trans (congrArg y eq.symm))).elim
  have back (i : Fin n) : ∃ j, f (.inr i) = .inl j := by
    cases eq : f (.inr i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j => exact (cross _ ((right i j).trans (congrArg y eq.symm))).elim
  obtain ⟨p,hp⟩ := lift (f := Sum.inr) (fun i => f (.inl i))
    (fun _ _ eq => Sum.inl.inj (f.injective eq)) out
  obtain ⟨q,hq⟩ := lift (f := Sum.inl) (fun i => f (.inr i))
    (fun _ _ eq => Sum.inr.inj (f.injective eq)) back
  refine ⟨p,q,?_,?_⟩
  · by_contra! same
    obtain ⟨rfl,rfl⟩ := same
    apply ne
    apply Equiv.ext
    rintro (i|i)
    · exact hp i
    exact hq i
  unfold value at cost
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at cost
  simp only [hp,hq] at cost
  exact cost

end Line
end
end SumRank
