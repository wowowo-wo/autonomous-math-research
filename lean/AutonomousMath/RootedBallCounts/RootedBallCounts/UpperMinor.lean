import RootedBallCounts.UpperMinorInputs

/-!
A conditional graph family theorem using only the induced separator,
the unit-ball case of the padded partition input, and family membership.
Small radii need no partition theorem.
-/
namespace RootedBallCounts.Pieces
open Real SimpleGraph Finset
noncomputable section
open scoped Classical

variable {V X : Type} [Fintype V] [Fintype X] {G : SimpleGraph V} {R : ℕ} {B : ℝ}

/-- Every unit ball stays intact with the required probability. A part
only needs connectivity and a center of ambient radius at most R. -/
structure UnitPads (G : SimpleGraph V) (R : ℕ) (B : ℝ) where
  J : Type
  [finite : Fintype J]
  p : J → Partition G V R
  w : J → ℝ
  nn : ∀ j, 0 ≤ w j
  mass : ∑ j, w j = 1
  protect : ∀ x, exp (-(B/R)) ≤ ∑ j,
    if ∀ y, G.Adj x y → (p j).part x = (p j).part y then w j else 0

theorem padding_of_unit (P : UnitPads G R B) : Nonempty (Padding G R (B/R)) := by
  let _ := P.finite
  refine ⟨⟨P.J,P.p,P.w,P.nn,P.mass,?_⟩⟩
  intro x y edge
  have each (j : P.J) (_ : j ∈ univ) :
      (if (P.p j).part x ≠ (P.p j).part y then P.w j else 0) +
      (if ∀ z, G.Adj x z → (P.p j).part x = (P.p j).part z then P.w j else 0) ≤ P.w j := by
    split
    · next ne =>
      rw [ite_eq_right (fun h => ne (h y edge)),add_zero]
    · rw [zero_add]
      split
      · exact le_rfl
      · exact P.nn j
  have sum := sum_le_sum each
  rw [sum_add_distrib,P.mass] at sum
  linarith only [sum,P.protect x,add_one_le_exp (-(B/R))]

omit [Fintype V] in
theorem trivial_padding (h : 1 ≤ B / R) : Nonempty (Padding G R (B/R)) := by
  let p : Partition G V R := ⟨id,id,fun x =>
    ⟨Reachable.refl _,show G.dist x x ≤ R by simp⟩,fun x y e =>
      by change x = y at e; subst y; exact .refl⟩
  refine ⟨⟨Unit,fun _ => p,fun _ => 1,fun _ => zero_le_one,by simp,?_⟩⟩
  intro x y _
  simp only [Fintype.sum_unique]
  split
  · exact h
  · exact zero_le_one.trans h

variable {T : ℕ → Type} [∀ n, Fintype (T n)]
variable (M : ∀ n, T n → SimpleGraph (Fin n))

theorem minor_bound {H : ℝ} {N : ℕ}
    (distinctRep : Glue.Distinct (fun n i => (M n i).Adj))
    (hh : 0 ≤ H) (size : 6 ≤ N) (cutoff : (40*H)^4 ≤ N)
    (separator : Separator M H N)
    (E : X → SimpleGraph V) (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (t : ∀ i, Deck G (E i) R)
    (rp : 0 < R) (rn : R ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V)
    (inside : ∀ i, member M (E i))
    (hereditary : ∀ i, member M (t i).reduced)
    (hb : 0 ≤ B) (unit : B < R → ∀ i, Nonempty (UnitPads (t i).reduced R B)) :
    log (max 1 (Fintype.card X : ℝ)) ≤
      min (Glue.factor H N * Fintype.card V)
        ((12*Glue.factor H N*B + 15)*((Fintype.card V:ℝ)/R)*log (Fintype.card V)) := by
  apply conditional_minor M distinctRep hh cutoff (split_of_separator M hh size cutoff separator)
    E distinct t rp rn hn inside hereditary hb
  intro i
  by_cases h : B < R
  · exact padding_of_unit (unit h i).some
  · exact trivial_padding ((one_le_div (Nat.cast_pos.mpr rp)).mpr (le_of_not_gt h))

end
end RootedBallCounts.Pieces
