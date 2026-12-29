import SumRank.Separated
import SumRank.Ramsey

/-! # Choosing an orientation before comparing separated rectangles -/


namespace SumRank
noncomputable section
open Finset Equiv

theorem triples (m : ℕ) :
    ∃ n : ℕ, ∀ A : Fin n → Fin n → ℝ, ∃ a : Fin m → Fin n,
      Function.Injective a ∧ UniformTurns (fun i j => A (a i) (a j)) := by
  obtain ⟨n,s⟩ := ramsey3 m (Bool × Bool)
  refine ⟨n,fun A => ?_⟩
  obtain ⟨a,mono,eq⟩ := s (fun i j k => (decide (0 ≤ turn A i j k),decide (0 ≤ turn A k j i)))
  by_cases up : ∃ i j k, i < j ∧ j < k ∧ 0 ≤ turn A (a i) (a j) (a k)
  · obtain ⟨i,j,k,h,g,p⟩ := up
    refine ⟨a,mono.injective,.inl ?_⟩
    intro u v w b c
    have test := congrArg Prod.fst (eq u v w i j k b c h g)
    simp [p] at test
    exact test
  by_cases dn : ∃ i j k, i < j ∧ j < k ∧ 0 ≤ turn A (a k) (a j) (a i)
  · obtain ⟨i,j,k,h,g,p⟩ := dn
    refine ⟨fun i => a i.rev,?_,.inl ?_⟩
    · intro i j e
      simpa using congrArg Fin.rev (mono.injective e)
    intro u v w b c
    have test := congrArg Prod.snd (eq w.rev v.rev u.rev i j k (Fin.rev_lt_rev.mpr c)
      (Fin.rev_lt_rev.mpr b) h g)
    simp [p] at test
    exact test
  refine ⟨a,mono.injective,.inr ⟨?_,?_⟩⟩
  · exact fun i j k h g => lt_of_not_ge fun p => up ⟨i,j,k,h,g,p⟩
  exact fun i j k h g => lt_of_not_ge fun p => dn ⟨k,j,i,h,g,p⟩

def UniformRect {m : ℕ} (A : Fin m → Fin m → ℝ) (e : ℝ) : Prop :=
  (∀ i j k l, i < j → j < k → k < l → -e ≤ rect A i j k l ∧ rect A i j k l ≤ e) ∨
  (∀ i j k l, i < j → j < k → k < l → e < rect A i j k l) ∨
  (∀ i j k l, i < j → j < k → k < l → rect A i j k l < -e)

theorem quadruples (m : ℕ) :
    ∃ n : ℕ, ∀ (A : Fin n → Fin n → ℝ) (e : ℝ), ∃ a : Fin m → Fin n,
      StrictMono a ∧ UniformRect (fun i j => A (a i) (a j)) e := by
  obtain ⟨n,s⟩ := ramsey4 m (Bool × Bool)
  refine ⟨n,fun A e => ?_⟩
  obtain ⟨a,mono,eq⟩ := s (fun i j k l => (decide (e < rect A i j k l),decide (rect A i j k l < -e)))
  refine ⟨a,mono,?_⟩
  by_cases up : ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ e < rect A (a i) (a j) (a k) (a l)
  · obtain ⟨i,j,k,l,h,g,o,p⟩ := up
    refine .inr (.inl ?_)
    intro u v w x b c d
    have test := congrArg Prod.fst (eq u v w x i j k l b c d h g o)
    simp [p] at test
    exact test
  by_cases dn : ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ rect A (a i) (a j) (a k) (a l) < -e
  · obtain ⟨i,j,k,l,h,g,o,p⟩ := dn
    refine .inr (.inr ?_)
    intro u v w x b c d
    have test := congrArg Prod.snd (eq u v w x i j k l b c d h g o)
    simp [p] at test
    exact test
  exact .inl fun i j k l h g o =>
    ⟨le_of_not_gt fun p => dn ⟨i,j,k,l,h,g,o,p⟩,le_of_not_gt fun p => up ⟨i,j,k,l,h,g,o,p⟩⟩

end
end SumRank
