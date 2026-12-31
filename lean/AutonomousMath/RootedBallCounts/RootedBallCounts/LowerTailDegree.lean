import RootedBallCounts.LowerTail
import RootedBallCounts.LowerSuppress

/-! The attachment is made at a degree-two vertex. The resulting graph
remains subcubic. The old vertices all belong to its two-core. -/

namespace RootedBallCounts
open SimpleGraph
open scoped Classical

namespace Tail
variable {A : Type} [Fintype A] {G : SimpleGraph A} {k : ℕ} {a : A}

private def incoming (x : A) : (graft G a k).neighborSet (.inl x) → Option (G.neighborSet x)
  | ⟨.inl y,h⟩ => some ⟨y,h⟩
  | ⟨.inr _,_⟩ => none

omit [Fintype A] in
private theorem incoming_inj (x : A) :
    Function.Injective (incoming (G := G) (a := a) (k := k) x) := by
  rintro ⟨y|i,h⟩ ⟨z|j,h'⟩ e
  · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (Option.some.inj e)))
  · contradiction
  · contradiction
  · have hi : i.val = 0 := h.2
    have hj : j.val = 0 := h'.2
    exact Subtype.ext (congrArg Sum.inr (Fin.ext (hi.trans hj.symm)))

private theorem at_old (hd : ∀ x, G.degree x ≤ 3) (ha : G.degree a ≤ 2)
    (x : A) : (graft G a k).degree (.inl x) ≤ 3 := by
  rw [← card_neighborSet_eq_degree]
  by_cases e : x = a
  · subst x
    have h := Fintype.card_le_of_injective _ (incoming_inj (G := G) (a := a) (k := k) a)
    rw [Fintype.card_option, card_neighborSet_eq_degree G a] at h
    omega
  · have hn (y : (graft G a k).neighborSet (.inl x)) :
        ∃ z ∈ G.neighborSet x, y.val = .inl z := by
      rcases y with ⟨y|i,h⟩
      · exact ⟨y,h,rfl⟩
      · exact (e h.1).elim
    choose f hf he using hn
    let g := fun y => (⟨f y,hf y⟩ : G.neighborSet x)
    have inj : Function.Injective g := by
      intro y z h
      have eq : f y = f z := congrArg Subtype.val h
      exact Subtype.ext (by rw [he,he,eq])
    have h := Fintype.card_le_of_injective _ inj
    rw [card_neighborSet_eq_degree G x] at h
    exact h.trans (hd x)

private def high : A ⊕ Fin k → ℕ := Sum.elim (fun _ => 0) (fun j => j.val + 1)

private theorem at_new (i : Fin k) : (graft G a k).degree (.inr i) ≤ 3 := by
  rw [← card_neighborSet_eq_degree]
  have hb (y : (graft G a k).neighborSet (.inr i)) :
      high y.val = i.val ∨ high y.val = i.val+2 := by
    rcases y with ⟨x|j,h⟩
    · exact Or.inl (Eq.symm h.2)
    · change (i.val+1 = j.val ∨ j.val+1 = i.val) at h
      change j.val+1 = i.val ∨ j.val+1 = i.val+2
      omega
  let f (y : (graft G a k).neighborSet (.inr i)) : Fin 3 :=
    ⟨high y.val - i.val,by have := hb y; omega⟩
  have hf : Function.Injective f := by
    intro y z e
    have hh : high y.val = high z.val := by
      have := hb y
      have := hb z
      have he : high y.val - i.val = high z.val - i.val := congrArg Fin.val e
      omega
    rcases y with ⟨y|j,h⟩ <;> rcases z with ⟨z|l,h'⟩
    · exact Subtype.ext (congrArg Sum.inl (h.1.trans h'.1.symm))
    · exact (Nat.zero_ne_add_one _ hh).elim
    · exact (Nat.zero_ne_add_one _ hh.symm).elim
    · exact Subtype.ext (congrArg Sum.inr (Fin.ext (Nat.succ.inj hh)))
  simpa using Fintype.card_le_of_injective _ hf

theorem degree (hd : ∀ x, G.degree x ≤ 3) (ha : G.degree a ≤ 2)
    (k : ℕ) (x : A ⊕ Fin k) : (graft G a k).degree x ≤ 3 := by
  cases x with
  | inl x => exact at_old hd ha x
  | inr i => exact at_new i

end Tail

namespace Core
variable {A : Type}

theorem two (P : Core A) (h : ℕ) : Tail.Two (P.stretched h) := by
  rintro ⟨a,_|⟨c,i⟩⟩
  · refine ⟨(a,start h 0),(a,start h 1),Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
    simp [start]
  · have before : ∃ y : Site A h, (P.stretched h).Adj (a,some (c,i)) y ∧
        y.1 = a ∧ (∀ j : Fin (h+1), y.2 = some (c,j) → j.val < i.val) := by
      by_cases e : i.val = 0
      · exact ⟨hub h a,Or.inl ⟨rfl,e⟩,rfl,fun j h => by contradiction⟩
      · refine ⟨(a,some (c,⟨i.val-1,by omega⟩)),Or.inl ⟨rfl,rfl,Or.inr ?_⟩,rfl,?_⟩
        · simp only; omega
        · intro j hj
          have he : (⟨i.val-1,by omega⟩ : Fin (h+1)) = j := (Prod.mk.inj (Option.some.inj hj)).2
          rw [← he]
          simp only; omega
    obtain ⟨y,hy,h₁,h₂⟩ := before
    by_cases e : i.val < h
    · let j : Fin (h+1) := ⟨i.val+1,by omega⟩
      refine ⟨y,(a,some (c,j)),hy,Or.inl ⟨rfl,rfl,Or.inl rfl⟩,?_⟩
      intro he
      exact (Nat.not_lt_of_ge (Nat.le_succ _)) (h₂ j (congrArg Prod.snd he))
    · have hi : i = Fin.last h := Fin.ext (by simp; omega)
      refine ⟨y,(P.next a c,tip h c),hy,Or.inr ⟨c,by rw [hi]; rfl,rfl,rfl⟩,?_⟩
      intro he
      exact P.moves a c ((congrArg Prod.fst he).symm.trans h₁)

end Core
end RootedBallCounts
