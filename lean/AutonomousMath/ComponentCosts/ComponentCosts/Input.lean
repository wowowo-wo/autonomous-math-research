import ComponentCosts.Components

/-! The number of layers is fixed before the field, copy count and
relation budget are chosen. -/

namespace ComponentCosts.Observations

open scoped Classical

structure Input (b : ℕ) where
  X : Type
  metric : MetricSpace X
  I : Type
  fin : Fintype I
  R : I → Set X
  nonempty : ∀ i, (R i).Nonempty
  point : X → I
  singleton : ∀ x, R (point x) = {x}
  m : ℕ
  loc : Fin m ≃ X × Fin b

namespace Input

variable {b : ℕ} {c : ℝ} (P : Input b)

def Budget (hc : 1 ≤ c) (K : Type) [Field K] (d r : ℕ) : Prop :=
  letI := P.metric
  QuotientBudget P.R (components P.R P.loc K d) hc r

/-- The positive distances are in a single set of size at most three. -/
def ThreeDistances : Prop :=
  letI := P.metric
  ∃ a b c : ℝ, ∀ x y : P.X, x ≠ y → dist x y ∈ ({a,b,c} : Set ℝ)

theorem to_code (hb : 0 < b) (hc : 1 ≤ c) (a : ℕ) :
    ∃ (G : Type) (_ : Finite G) (U : G → Set G), (∀ i, i ∉ U i) ∧
      ∀ (K : Type) [Field K], fractional K U = 3 ∧
      ∀ (d r : ℕ), 0 < d →
        (LinearBroadcast K U d r ↔ 3*d < r ∨
          (3*d = r ∧ P.Budget hc K d (a*d))) := by
  let := P.metric
  let := P.fin
  exact component_normal_form P.R P.loc P.point P.singleton P.nonempty hb hc a

theorem budget_add (hb : 0 < b) (hc : 1 ≤ c) (K : Type) [Field K] (a : ℕ)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (x : P.Budget hc K d (a*d)) (y : P.Budget hc K e (a*e)) :
    P.Budget hc K (d+e) (a*(d+e)) := by
  obtain ⟨G,hG,U,hu,h⟩ := P.to_code hb hc a
  have key (n : ℕ) (hn : 0 < n) : BlockFit K U n (3*n) ↔ P.Budget hc K n (a*n) := by
    rw [← broadcast_iff hu, (h K).2 _ _ hn]
    simp
  apply (key _ (by omega)).mp
  rw [Nat.mul_add]
  exact blockFit_add ((key d hd).mpr x) ((key e he).mpr y)

/-- Positive lengths meeting a fixed rational per-copy budget, with zero. -/
def feasibleSizes (hb : 0 < b) (hc : 1 ≤ c) (K : Type) [Field K] (a : ℕ) :
    AddSubmonoid ℕ where
  carrier := {d | d = 0 ∨ P.Budget hc K d (a*d)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro d e hd he
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simpa using he
    rcases Nat.eq_zero_or_pos e with rfl | k
    · simpa using hd
    exact Or.inr (P.budget_add hb hc K a h k
      (Or.resolve_left hd h.ne') (Or.resolve_left he k.ne'))

theorem mem_feasibleSizes (hb : 0 < b) (hc : 1 ≤ c) (K : Type) [Field K] (a : ℕ)
    {d : ℕ} (hd : 0 < d) : d ∈ P.feasibleSizes hb hc K a ↔ P.Budget hc K d (a*d) :=
  or_iff_right hd.ne'

end Input
end ComponentCosts.Observations
