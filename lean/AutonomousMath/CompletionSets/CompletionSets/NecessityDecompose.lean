import CompletionSets.NecessityTest

/-! # Recovering the nonnegative vertex allowances -/

namespace CompletionSets.Necessity
noncomputable section
open scoped Classical

variable {X : Type*}

variable {w : Table X} {a b c d i j : X}

def allowance (w : Table X) (a b c : X) := (w a b + w a c - w b c)/2

theorem allowance_swap (sym : ∀ x y, w x y = w y x) (a b c : X) :
    allowance w a b c = allowance w a c b := by
  unfold allowance
  rw [sym b c,add_comm]

theorem allowance_move (sym : ∀ x y, w x y = w y x) (four : Balance w)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) :
    allowance w a b c = allowance w a b d := by
  by_cases cd : c = d
  · rw [cd]
  have eq := four a c b d ac ab ad bc.symm cd bd
  unfold allowance
  linarith only [eq,sym b c]

/-- One can replace the auxiliary pair one vertex at a time, swapping
the order when necessary. -/
theorem allowance_unique (sym : ∀ x y, w x y = w y x) (four : Balance w)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j) :
    allowance w a b c = allowance w a i j := by
  by_cases bi : b = i
  · subst i
    exact allowance_move sym four ab ac bc aj ij
  exact (allowance_move sym four ab ac bc ai bi).trans
    ((allowance_swap sym a b i).trans (allowance_move sym four ai ab (Ne.symm bi) aj ij))

theorem allowance_nonneg (sym : ∀ x y, w x y = w y x) (tri : Triangle w)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 0 ≤ allowance w a b c := by
  unfold allowance
  linarith only [tri b a c ab.symm bc ac,sym a b]

theorem allowance_le (tri : Triangle w)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : allowance w a b c ≤ w a b := by
  unfold allowance
  linarith only [tri a b c ab ac bc]

/-- When at most one other point exists, give a allowance zero. -/
theorem center (nn : ∀ x y, 0 ≤ w x y) (sym : ∀ x y, w x y = w y x)
    (tri : Triangle w) (four : Balance w) (a : X) :
    ∃ k : ℝ, 0 ≤ k ∧ (∀ i, a ≠ i → k ≤ w a i) ∧
      ∀ i j, a ≠ i → a ≠ j → i ≠ j → k = allowance w a i j := by
  by_cases others : ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨b,c,ab,ac,bc⟩ := others
    have eq := fun i j (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j) =>
      allowance_unique sym four ab ac bc ai aj ij
    refine ⟨allowance w a b c,allowance_nonneg sym tri ab ac bc,?_,eq⟩
    intro i ai
    by_cases ib : i = b
    · rw [ib]
      exact allowance_le tri ab ac bc
    rw [eq i b ai ab ib]
    exact allowance_le tri ai ab ib
  exact ⟨0,le_rfl,fun i _ => nn a i,fun i j ai aj ij => (others ⟨i,j,ai,aj,ij⟩).elim⟩

theorem decompose (nn : ∀ x y, 0 ≤ w x y) (sym : ∀ x y, w x y = w y x)
    (tri : Triangle w) (four : Balance w) : Star w := by
  by_cases hasPoint : Nonempty X
  · obtain ⟨a⟩ := hasPoint
    obtain ⟨k,nk,le,eq⟩ := center nn sym tri four a
    let u (i) := if a = i then k else w a i - k
    have ua : u a = k := ite_eq_left rfl
    have ui (i) (ai : a ≠ i) : u i = w a i - k := ite_eq_right ai
    refine ⟨u,fun i => ?_,fun i j ij => ?_⟩
    · by_cases ai : a = i
      · rw [← ai,ua]
        exact nk
      rw [ui i ai]
      exact sub_nonneg.mpr (le i ai)
    by_cases ai : a = i
    · subst i
      rw [ua,ui j ij]
      linarith
    by_cases aj : a = j
    · subst j
      rw [ua,ui i ai,sym i a]
      linarith
    rw [ui i ai,ui j aj,eq i j ai aj ij]
    unfold allowance
    linarith
  exact ⟨fun _ => 0,fun _ => le_rfl,fun i => (hasPoint ⟨i⟩).elim⟩

end
end CompletionSets.Necessity
