import IntervalLink.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! # The order on words of letters followed by bits -/
namespace IntervalLink

structure Word (L d M : ℕ) where
  key : Fin L → Fin (2*d)
  off : Fin L → Fin (2*M)
  bit : Fin (2*d) → Fin 2
  deriving Fintype

namespace Word
variable {L d M : ℕ}
abbrev letter (x : Word L d M) (l : Fin L) := toLex (x.key l, x.off l)
def code (x : Word L d M) := toLex (toLex x.letter, toLex x.bit)

@[ext] theorem ext {x y : Word L d M} (a : ∀ l, x.key l = y.key l)
    (b : ∀ l, x.off l = y.off l) (c : ∀ s, x.bit s = y.bit s) : x = y := by
  cases x; cases y; congr <;> funext i
  · exact a i
  · exact b i
  · exact c i

theorem code_inj : Function.Injective (@code L d M) := by
  intro x y h
  simp only [code, toLex.injective.eq_iff, Prod.mk.injEq] at h
  have g (l) := congrFun h.1 l
  exact ext (fun i => congrArg Prod.fst (toLex.injective (g i)))
    (fun i => congrArg Prod.snd (toLex.injective (g i))) (congrFun h.2)

noncomputable instance : LinearOrder (Word L d M) := LinearOrder.lift' code code_inj

variable {x y u v : Word L d M} {l : Fin L}
theorem lt_iff : x < y ↔
    (∃ l, (∀ i < l, x.letter i = y.letter i) ∧ x.letter l < y.letter l) ∨
    (x.letter = y.letter ∧ ∃ s, (∀ j < s, x.bit j = y.bit j) ∧ x.bit s < y.bit s) := by
  change x.code < y.code ↔ _
  rw [code,code,Prod.Lex.toLex_lt_toLex]
  simp only [toLex.injective.eq_iff]
  rfl

theorem letter_le (h : x ≤ y) (e : ∀ i < l, x.letter i = y.letter i) :
    x.letter l ≤ y.letter l := by
  apply Pi.apply_le_of_toLex _ e
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  rcases lt_iff.mp h with a|⟨a,-⟩
  · exact le_of_lt a
  · rw [a]

theorem between (h : u ∈ Set.Icc x y) (e : ∀ i < l, x.letter i = y.letter i) :
    ∀ i < l, x.letter i = u.letter i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    have f : ∀ j < i, x.letter j = u.letter j := fun j hj => ih j hj (hj.trans hi)
    exact le_antisymm (letter_le h.1 f)
      ((letter_le h.2 (fun j hj => (f j hj).symm.trans (e j (hj.trans hi)))).trans_eq (e i hi).symm)

theorem translate (h : x < u)
    (hk : ∀ i, (y.key i : ℤ) - x.key i = (v.key i : ℤ) - u.key i)
    (ho : ∀ i, (y.off i : ℤ) - x.off i = (v.off i : ℤ) - u.off i)
    (hb : ∀ j, (y.bit j : ℤ) - x.bit j = (v.bit j : ℤ) - u.bit j) : y < v := by
  have eq (i) (e : x.letter i = u.letter i) : y.letter i = v.letter i := by
    simp only [letter, toLex.injective.eq_iff, Prod.mk.injEq] at *
    have := hk i
    have := ho i
    omega
  apply lt_iff.mpr
  rcases lt_iff.mp h with ⟨l,a,b⟩|⟨a,s,g,t⟩
  · left
    refine ⟨l,fun i hi => eq i (a i hi),?_⟩
    simp only [letter,Prod.Lex.toLex_lt_toLex] at b ⊢
    have := hk l
    have := ho l
    omega
  · right
    refine ⟨funext fun i => eq i (congrFun a i),s,fun j hj => ?_,?_⟩
    · have := hb j
      have := g j hj
      omega
    · have := hb s
      omega
end Word
end IntervalLink
