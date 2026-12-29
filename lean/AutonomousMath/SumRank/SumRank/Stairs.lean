import SumRank.Alternate
import Mathlib.Tactic.Ring

/-! # Interlaced rows and columns -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {n r : ℕ} {A : Fin n → Fin n → ℝ} {B e t : ℝ}

theorem stairs {C : Fin r → Fin r → ℝ}
    (low : ∀ i, -e ≤ C i i)
    (small : ∀ i j, i ≤ j → C i j ≤ e)
    (drop : ∀ i j, j < i → C i j < 3*e - B) (le : 2*e ≤ B)
    (cost : t ≤ B - (2+2*r)*e) : Gap C t := by
  intro p hp
  obtain ⟨i,lt⟩ := descent p hp
  let dif (j : Fin r) := C j j - C j (p j) + 2 * e
  have nn (j : Fin r) (_ : j ∈ univ) : 0 ≤ dif j := by
    dsimp only [dif]
    rcases le_or_gt j (p j) with s|s
    · linarith only [low j,small j _ s]
    linarith only [low j,drop j _ s,le]
  have key : B - 2*e < ∑ j, dif j := by
    refine lt_of_lt_of_le ?_ (single_le_sum nn (mem_univ i))
    dsimp only [dif]
    linarith only [low i,drop i _ lt]
  simp only [dif, sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at key
  linarith only [key,cost]

def Flat (A : Fin n → Fin n → ℝ) (e : ℝ) : Prop :=
  ∀ i j, i < j → -e ≤ A i j ∧ A i j ≤ e

theorem interlace (big : 2*r+2 ≤ n)
    (ls : ∀ i j, i < j → B < loss A i j) (flat : Flat A e)
    (pos : ∀ i j k, i < j → j < k → 0 ≤ turn A i j k)
    (le : 2*e ≤ B) (cost : t ≤ B - (2+2*r)*e) : Minor A r t := by
  let a (i : Fin r) : Fin n := ⟨2*i.val+1,by omega⟩
  let b (i : Fin r) : Fin n := ⟨2*i.val+2,by omega⟩
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨n-1,by omega⟩
  have ab (i j : Fin r) (s : i ≤ j) : a i < b j := by simp only [a,b,Fin.lt_def]; omega
  refine ⟨a,b,stairs (fun i => (flat _ _ (ab i i le_rfl)).1)
    (fun i j s => (flat _ _ (ab i j s)).2) ?_ le cost⟩
  intro i j lt
  have h₁ : u < b j := by simp only [u,b,Fin.lt_def]; omega
  have h₂ : b j < a i := by simp only [a,b,Fin.lt_def]; omega
  have h₃ : a i < v := by simp only [a,v,Fin.lt_def]; omega
  have p := pos u (b j) v h₁ (h₂.trans h₃)
  have q := pos (b j) (a i) v h₂ h₃
  have l := ls _ _ h₂
  unfold loss at l
  unfold turn at p q
  linarith only [l,p,q,(flat _ _ h₁).2,(flat _ _ h₃).2,(flat _ _ (h₁.trans (h₂.trans h₃))).1]

theorem principal (big : r ≤ n) (ls : ∀ i j, i < j → B < loss A i j)
    (flat : Flat A e) (inc : ∀ i j k, i < j → j < k → turn A i j k < 0)
    (dec : ∀ i j k, k < j → j < i → turn A i j k < 0)
    (nn : 0 ≤ t) (cost : t ≤ B - 2*e) : Minor A r t := by
  let a : Fin r → Fin n := Fin.castLE big
  have s : StrictMono a := fun _ _ h => h
  refine ⟨a,a,alternating nn (fun i j k h g => inc _ _ _ (s h) (s g))
    (fun i j k h g => dec _ _ _ (s h) (s g)) ?_⟩
  intro i j k lt lt'
  have l := ls _ _ (s lt)
  unfold loss at l
  linarith only [l,cost,(flat _ _ (s lt)).1,(flat _ _ (s lt')).2]

end
end SumRank
