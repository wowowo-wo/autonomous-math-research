import RootedBallCounts.UpperMinorReduce
import RootedBallCounts.UpperMinorEstimate
import RootedBallCounts.UpperSeparator

/-!
The minor-exclusion argument conditional on two structural inputs. The
separator assumption concerns representatives for the hereditary class.
The padding assumption is needed only on the remaining large components.
-/
namespace RootedBallCounts.Pieces
open Real SimpleGraph Finset
noncomputable section
open scoped Classical

variable {V X : Type} [Fintype V] [Fintype X] {G : SimpleGraph V} {R : ℕ}

omit [Fintype X] in
theorem reduced_distinct (E : X → SimpleGraph V)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j) (t : ∀ i, Deck G (E i) R)
    (i j : X) (iso : Nonempty ((t i).reduced ≃g (t j).reduced)) : i = j := by
  apply distinct
  let f := (t i).s.symm.trans (t j).s
  have matchBalls (x : V) :
      Nonempty ((E i).induce (sphereBall (E i) x R) ≃g
        (E j).induce (sphereBall (E j) (f x) R)) := by
    obtain ⟨y,rfl⟩ := (t i).s.surjective x
    rw [show f ((t i).s y) = (t j).s y by simp [f]]
    exact ⟨((t i).same y).some.symm.trans ((t j).same y).some⟩
  exact restore f matchBalls ⟨(t i).lift.symm.trans (iso.some.trans (t j).lift)⟩

theorem deck_sparse (E : X → SimpleGraph V)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (t : ∀ i, Deck G (E i) R) (rp : 0 < R) (rn : R ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (pads : ∀ i, Nonempty (Padding (t i).reduced R (B/R)))
    (sparse : ∀ i, ((arcs (t i).reduced).card : ℝ) ≤ A * Fintype.card V) :
    log (max 1 (Fintype.card X : ℝ)) ≤
      (12*A*B + 15)*((Fintype.card V:ℝ)/R)*log (Fintype.card V) := by
  have diff := reduced_distinct E distinct t
  rcases isEmpty_or_nonempty (large G R) with emp | ne
  · have sub : Subsingleton X := ⟨fun i j =>
      diff i j ⟨⟨Equiv.refl _,fun {x _} => isEmptyElim x⟩⟩⟩
    have bound : (Fintype.card X : ℝ) ≤ 1 := by exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr sub
    rw [max_eq_left bound,log_one]
    exact mul_nonneg (by positivity)
      (log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card V by omega)))
  · have le : Fintype.card (large G R) ≤ Fintype.card V :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    exact sparse_estimate (fun i => (t i).reduced) diff _ _ (fun i => (t i).allowed)
      rp rn hn le le (fun i => (t i).big) ha hb pads sparse

variable {T : ℕ → Type} [∀ n, Fintype (T n)]
variable (M : ∀ n, T n → SimpleGraph (Fin n))
def member (G : SimpleGraph V) : Prop :=
  ∃ j, Nonempty (G ≃g M (Fintype.card V) j)

theorem family_size (E : X → SimpleGraph V)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (inside : ∀ i, member M (E i)) :
    Fintype.card X ≤ Fintype.card (T (Fintype.card V)) := by
  choose j h using inside
  have inj : Function.Injective j := by
    intro x y eq
    have hx := h x
    rw [eq] at hx
    exact distinct x y ⟨hx.some.trans (h y).some.symm⟩
  exact Fintype.card_le_of_injective j inj

omit [∀ n, Fintype (T n)] in
theorem arc_bound {A : ℝ} (inside : member M G)
    (le : ∀ i, ((Glue.edges (M (Fintype.card V) i).Adj).card : ℝ) ≤ A) :
    ((arcs G).card : ℝ) ≤ A := by
  obtain ⟨i,⟨f⟩⟩ := inside
  apply le_trans _ (le i)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun p => (f p.1, f p.2))
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,f.map_adj_iff.mpr (mem_filter.mp hp).2⟩
  · intro p _ q _ eq
    exact Prod.ext (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq))

/-- Simultaneous order and radius estimates. Families are unlabelled in the
sense that distinct indices represent nonisomorphic graphs. The same
dictionary of class representatives must include each original graph
and its restriction to the components of order greater than R. -/
theorem conditional_minor {H B : ℝ} {N : ℕ}
    (sep : Glue.Distinct (fun n i => (M n i).Adj))
    (hh : 0 ≤ H) (cutoff : (40*H)^4 ≤ N)
    (splits : Glue.Splits (fun n i => (M n i).Adj) H N)
    (E : X → SimpleGraph V) (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (t : ∀ i, Deck G (E i) R)
    (rp : 0 < R) (rn : R ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V)
    (inside : ∀ i, member M (E i))
    (hereditary : ∀ i, member M (t i).reduced)
    (hb : 0 ≤ B) (pads : ∀ i, Nonempty (Padding (t i).reduced R (B/R))) :
    log (max 1 (Fintype.card X : ℝ)) ≤
      min (Glue.factor H N * Fintype.card V)
        ((12*Glue.factor H N*B + 15)*((Fintype.card V:ℝ)/R)*log (Fintype.card V)) := by
  have lin := Glue.linear (fun n i => (M n i).Adj) sep hh cutoff splits
  have hA : 1 ≤ Glue.factor H N := by
    unfold Glue.factor
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have ha := zero_le_one.trans hA
  apply le_min
  · apply le_trans _ (lin _ hn).1
    exact log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le_max le_rfl (Nat.cast_le.mpr (family_size M E distinct inside)))
  · apply deck_sparse E distinct t rp rn hn ha hb pads
    intro i
    have le : Fintype.card (large G R) ≤ Fintype.card V :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) ha)
    by_cases h : 2 ≤ Fintype.card (large G R)
    · exact arc_bound M (hereditary i) (lin _ h).2
    · have crude := card_le_univ (arcs (t i).reduced)
      rw [Fintype.card_prod] at crude
      have size : (arcs (t i).reduced).card ≤ Fintype.card (large G R) :=
        crude.trans (by
          have atMost : Fintype.card (large G R) ≤ 1 := by omega
          simpa only [mul_one] using Nat.mul_le_mul_left (Fintype.card (large G R)) atMost)
      exact (Nat.cast_le.mpr size).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hA)

end
end RootedBallCounts.Pieces
