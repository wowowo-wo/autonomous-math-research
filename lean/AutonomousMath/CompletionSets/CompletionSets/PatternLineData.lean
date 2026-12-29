import CompletionSets.Pattern

/-! # Forcing a correction at all observed pairs with small changes -/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical
open Finset

variable {X : Type*}

namespace Line

variable {P : Spec X} {d e : Table X} {i j : X}

/-- Pairs with a small enough change can be prescribed exactly in both boxes. -/
def close (P : Spec X) (d e : Table X) (x y : X) : Prop :=
  d x y ≤ e x y + P.δ x y ∧ e x y ≤ d x y + P.δ x y

theorem close_equal (P : Spec X) (eq : d i j = e i j) : close P d e i j := by
  rw [close,eq]
  exact ⟨le_add_of_nonneg_right (P.dn _ _),le_add_of_nonneg_right (P.dn _ _)⟩

theorem close_symm (a : Strict d) (b : Strict e) (h : close P d e i j) :
    close P d e j i := by
  rw [close,a.symm j i,b.symm j i,P.ds j i]
  exact h

def data (P : Spec X) (a : Strict d) (b : Strict e)
    (exactH : ∀ i j, i ≠ j → P.H i j → close P d e i j) : Data P where
  L x y := if close P d e x y then d x y else min (d x y) (e x y)
  U x y := if close P d e x y then d x y else max (d x y) (e x y)
  ls x y := by
    rw [show close P d e x y ↔ close P d e y x from
      ⟨close_symm a b,close_symm a b⟩,a.symm x y,b.symm x y]
  us x y := by
    rw [show close P d e x y ↔ close P d e y x from
      ⟨close_symm a b,close_symm a b⟩,a.symm x y,b.symm x y]
  exact_on i j ne h := by simp only [ite_eq_left (exactH i j ne h)]

theorem satisfies (a : Strict d) (b : Strict e)
    (exactH : ∀ i j, i ≠ j → P.H i j → close P d e i j) :
    Satisfies P (data P a b exactH) d := by
  refine ⟨a,fun i j _ _ => ?_⟩
  simp only [data]
  split
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨min_le_left _ _,le_max_left _ _⟩

theorem transfer (h : Works P) (a : Strict d) (b : Strict e)
    (exactH : ∀ i j, i ≠ j → P.H i j → close P d e i j) :
    ∃ q, Strict q ∧ Within P.b d q ∧
      ∀ i j, i ≠ j → P.E i j → close P d e i j → q i j = e i j := by
  have rev (i j) (ne : i ≠ j) (m : P.H i j) := (exactH i j ne m).symm
  have changed : Changed P (data P a b exactH) (data P b a rev) := by
    intro i j _ _
    have iff : close P e d i j ↔ close P d e i j := and_comm
    by_cases c : close P d e i j
    · simp only [data,ite_eq_left c,ite_eq_left (iff.mpr c)]
      exact ⟨c.1,c.2,c.1,c.2⟩
    simp only [data,ite_eq_right c,ite_eq_right (mt iff.mp c),min_comm (e i j),
      max_comm (e i j)]
    exact ⟨le_add_of_nonneg_right (P.dn _ _),le_add_of_nonneg_right (P.dn _ _),
      le_add_of_nonneg_right (P.dn _ _),le_add_of_nonneg_right (P.dn _ _)⟩
  obtain ⟨q,m,r⟩ := h _ _ d e changed (satisfies a b exactH) (satisfies b a rev)
  refine ⟨q,m.1,r,fun i j ne obs c => ?_⟩
  have c' : close P e d i j := c.symm
  have eq := m.2 i j ne obs
  simp only [data,ite_eq_left c'] at eq
  exact le_antisymm eq.2 eq.1

end Line

end
end CompletionSets.Pattern
