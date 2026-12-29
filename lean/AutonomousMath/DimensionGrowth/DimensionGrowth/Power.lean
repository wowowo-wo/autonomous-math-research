import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-! Iterated color sets for strictly increasing windows. -/
namespace DimensionGrowth

universe u

variable {A C : Type u} [LinearOrder A] {n : ℕ}

def Rising (n : ℕ) (s : ℕ → A) : Prop :=
  ∀ i j, i < j → j < n → s i < s j

def Agree (n : ℕ) (s t : ℕ → A) : Prop := ∀ i, i < n → s i = t i

def tail (s : ℕ → A) : ℕ → A := fun i => s (i+1)

def Local (n : ℕ) (f : (ℕ → A) → C) : Prop := ∀ s t, Agree n s t → f s = f t

def Proper (n : ℕ) (f : (ℕ → A) → C) : Prop :=
  ∀ s, Rising (n+1) s → f s ≠ f (tail s)

def extension (n : ℕ) (f : (ℕ → A) → C) (s : ℕ → A) : Set C :=
  {c | ∃ t, Rising (n+1) t ∧ Agree n s t ∧ f t = c}

theorem extension_local (n : ℕ) (f : (ℕ → A) → C) : Local n (extension n f) := by
  intro s t h
  ext c
  constructor
  · rintro ⟨u,hu,hs,rfl⟩
    exact ⟨u,hu,fun i hi => (h i hi).symm.trans (hs i hi),rfl⟩
  · rintro ⟨u,hu,ht,rfl⟩
    exact ⟨u,hu,fun i hi => (h i hi).trans (ht i hi),rfl⟩

theorem extension_proper (hn : 0 < n) {f : (ℕ → A) → C}
    (hl : Local (n+1) f) (hp : Proper (n+1) f) : Proper n (extension n f) := by
  intro s hs eq
  have h : f s ∈ extension n f s := ⟨s,hs,fun _ _ => rfl,rfl⟩
  rw [eq] at h
  obtain ⟨t,ht,he,hf⟩ := h
  let u : ℕ → A := fun i => Nat.casesOn i (s 0) t
  have hh : s 0 < t 0 := (hs 0 1 (by omega) (by omega)).trans_eq (he 0 hn)
  have hr : Rising (n+1+1) u := by
    intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        change s 0 < t j
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · exact hh
        · exact hh.trans (ht 0 j hj' (by omega))
      | succ i => exact ht i j (by omega) (by omega)
  have ha : Agree (n+1) s u := by
    rintro (_|i) hi
    · rfl
    · exact he i (by omega)
  exact hp u ((by exact hr)) ((hl s u ha).symm.trans hf.symm)

def tower (q : ℕ) : ℕ → ℕ
  | 0 => q
  | k+1 => tower (2^q) k

theorem alphabet_bound [Fintype A] (k : ℕ) {C : Type u} [Fintype C]
    (f : (ℕ → A) → C) (hl : Local (k+1) f) (hp : Proper (k+1) f) :
    Fintype.card A ≤ tower (Fintype.card C) k := by
  induction k generalizing C with
  | zero =>
    have diff (a b : A) (hab : a < b) : f (fun _ => a) ≠ f (fun _ => b) := by
      let s : ℕ → A := fun i => if i = 0 then a else b
      have hs : Rising 2 s := by
        intro i j hij hj
        have hi : i = 0 := by omega
        have hj' : j = 1 := by omega
        simpa [s,hi,hj'] using hab
      have h₁ := hl (fun _ => a) s (by
        intro i hi
        have : i = 0 := by omega
        simp [s,this])
      have h₂ := hl (fun _ => b) (tail s) (by intro i hi; simp [tail,s])
      rw [h₁,h₂]
      exact hp s hs
    apply Fintype.card_le_of_injective (fun a => f (fun _ => a))
    intro a b h
    rcases lt_trichotomy a b with lt|eq|gt
    · exact (diff a b lt h).elim
    · exact eq
    · exact (diff b a gt h.symm).elim
  | succ k ih =>
    have h := ih (extension (k+1) f) (extension_local _ _)
      (extension_proper (Nat.succ_pos _) hl hp)
    simpa only [Fintype.card_set,tower] using h

end DimensionGrowth
