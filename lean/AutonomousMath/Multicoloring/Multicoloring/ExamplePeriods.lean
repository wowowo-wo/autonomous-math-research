import Multicoloring.ArithmeticExtremes

/-! The exact transient and eventual periods of the explicit examples.
A period condition here is equality of the minimum costs after subtracting
the linear part at each width. -/

namespace Multicoloring.Arithmetic

open Kneser

/-- At a fixed width, an excess of t means that r*d+t is the minimum cost. -/
def Excess (cost : ℕ → ℕ → Prop) (r d t : ℕ) : Prop :=
  cost d (r*d+t) ∧ ∀ n, cost d n → r*d+t ≤ n

def Repeats (cost : ℕ → ℕ → Prop) (r m p : ℕ) : Prop :=
  ∀ d ≥ m, ∀ t, Excess cost r d t ↔ Excess cost r (d+p) t

variable {cost : ℕ → ℕ → Prop} {r m p : ℕ} {M : AddSubmonoid ℕ}

theorem repeats_iff
    (h : ∀ d n, cost d n ↔ r*d < n ∨ (n = r*d ∧ d ∈ M)) :
    Repeats cost r m p ↔ ∀ d ≥ m, (d ∈ M ↔ d+p ∈ M) := by
  have test (d) : Excess cost r d 0 ↔ d ∈ M := by
    simp only [Excess,h,Nat.add_zero,lt_self_iff_false,false_or,true_and]
    exact and_iff_left (fun n hn => by omega)
  constructor
  · intro rep d hd
    rw [← test, ← test]
    exact rep d hd 0
  · intro period d hd t
    have localCost (a u : ℕ) : Excess cost r a u ↔
        (u = 0 ∧ a ∈ M) ∨ (u = 1 ∧ a ∉ M) := by
      simp only [Excess,h]
      constructor
      · rintro ⟨w,lb⟩
        have h1 := lb (r*a+1) (Or.inl (by omega))
        by_cases mem : a ∈ M
        · have h0 := lb (r*a) (Or.inr ⟨rfl,mem⟩)
          exact Or.inl ⟨by omega,mem⟩
        · have := w.resolve_right fun s => mem s.2
          exact Or.inr ⟨by omega,mem⟩
      · rintro (⟨rfl,mem⟩|⟨rfl,mem⟩)
        · exact ⟨Or.inr ⟨rfl,mem⟩,fun n hn => by omega⟩
        · exact ⟨Or.inl (by omega),fun n hn => hn.resolve_right fun s => mem s.2⟩
    rw [localCost,localCost,period d hd]

theorem periods (h m p : ℕ) :
    Repeats (Palette (chain h).adj) 3 m p ↔ 2^h ∣ p := by
  rw [repeats_iff (exponential_period h).2.2.2.2]
  change (∀ d ≥ m, (2^h ∣ d ↔ 2^h ∣ d+p)) ↔ _
  constructor
  · intro hp
    have lb : m ≤ 2^h*m :=
      (one_mul m).symm.le.trans (Nat.mul_le_mul_right m (show 1 ≤ 2^h by
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)))
    have div : 2^h ∣ 2^h*m := dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right div).mpr ((hp _ lb).mp div)
  · exact fun hp _ _ => Nat.dvd_add_iff_left hp

theorem transient (h m p : ℕ) (pos : 0 < h) (hp : 0 < p) :
    Repeats (Palette (threshold h).adj) 3 m p ↔ 2^h ≤ m := by
  rw [repeats_iff (exponential_atoms h).2.2.1.2.2]
  change (∀ d ≥ m, (d = 0 ∨ 2^h ≤ d ↔ d+p = 0 ∨ 2^h ≤ d+p)) ↔ _
  constructor
  · intro rep
    have large : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) pos.ne'
    by_contra! l
    have := rep (2^h-1) (by omega)
    omega
  · intro l d hd
    omega

end Multicoloring.Arithmetic
