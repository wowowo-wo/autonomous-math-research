import RankFour.SimultaneousRank
import RankFour.VisibleFlips
import RankFour.PackedAction
import Mathlib.LinearAlgebra.Determinant

/-! Forcing a word to act nontrivially by one negative signed equation. -/

namespace RankFour.Visible
open Module Signed

variable {α β : Type} (R : β → FreeGroup α) (w : FreeGroup α)

abbrev Letter (α : Type) := α ⊕ Fin 3 ⊕ Fin 3

def old (a : FreeGroup α) : FreeGroup (Letter α) :=
  FreeGroup.lift (fun i => FreeGroup.of (.inl i)) a

def last : FreeGroup (Letter α) :=
  let t (i : Fin 3) := twist (old w) (FreeGroup.of (.inr (.inl i)))
      (FreeGroup.of (.inr (.inr i)))
  t 0 * t 1 * t 2

def system : Option β → FreeGroup (Letter α)
  | some b => old (R b)
  | none => last w

def negative : Option β → Bool
  | some _ => false
  | none => true

theorem eval_old {G : Type} [Group G] (x : Letter α → G) (u : FreeGroup α) :
    FreeGroup.lift x (old u) = FreeGroup.lift (fun i => x (.inl i)) u := by
  induction u using FreeGroup.induction_on with
  | one => simp [old]
  | of i => simp [old]
  | inv_of i h => simp [old]
  | mul x y hx hy => unfold old at *; rw [map_mul, map_mul, map_mul, hx, hy]

theorem eval_last {G : Type} [Group G] (x : Letter α → G) :
    FreeGroup.lift x (last w) =
      let a := FreeGroup.lift (fun i => x (.inl i)) w
      let t (i : Fin 3) := twist a (x (.inr (.inl i))) (x (.inr (.inr i)))
      t 0 * t 1 * t 2 := by
  simp only [last, twist, map_mul, map_inv, FreeGroup.lift_apply_of, eval_old]

variable {K : Type} [Field K] {d : ℕ}

private theorem det_twist (x y z : (End K (Fin d → K))ˣ) :
    LinearMap.det (twist x y z).val = 1 := by
  have e : Units.map (LinearMap.det : End K (Fin d → K) →* K) (twist x y z) = 1 := by
    rw [twist, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv]
    let D := Units.map (LinearMap.det : End K (Fin d → K) →* K)
    rw [mul_comm (D x) (D z), mul_assoc (D z) (D x), mul_inv_cancel, mul_one,
      mul_inv_cancel, mul_one, mul_inv_cancel]
  exact congrArg Units.val e

theorem necessary [NeZero d] (two : (2 : K) ≠ 0)
    (sol : Solvable (system R w) negative K d) :
    Even d ∧ ∃ v : α → (End K (Fin d → K))ˣ, (∀ b, FreeGroup.lift v (R b) = 1) ∧
      FreeGroup.lift v w ≠ 1 := by
  obtain ⟨x,h⟩ := sol
  have hit : (FreeGroup.lift x (last w)).val = -1 := h none
  rw [eval_last] at hit
  dsimp only at hit
  constructor
  · have e := congrArg LinearMap.det hit
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, det_twist, det_twist,
      det_twist, one_mul, one_mul, ← neg_one_smul K (1 : End K (Fin d → K)),
      LinearMap.det_smul, map_one, mul_one, finrank_pi, Fintype.card_fin] at e
    by_contra n
    rw [(Nat.not_even_iff_odd.mp n).neg_one_pow] at e
    exact two (by rw [one_add_one_eq_two.symm, ← eq_neg_iff_add_eq_zero]; exact e)
  · refine ⟨fun i => x (.inl i), fun b => ?_, ?_⟩
    · apply Units.ext
      rw [← eval_old]
      exact h (some b)
    · intro e
      rw [e] at hit
      simp only [twist, inv_one, one_mul, mul_one, mul_inv_cancel, Units.val_one] at hit
      obtain ⟨z,hz⟩ := exists_ne (0 : Fin d → K)
      have eq : z = -z := LinearMap.congr_fun hit z
      exact hz ((smul_eq_zero.mp (show (2 : K) • z = 0 by
        rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact eq)).resolve_left two)

private theorem lift_comp {Q G : Type} [Group Q] [Group G] (f : Q →* G) (v : α → Q)
    (a : FreeGroup α) :
    FreeGroup.lift (fun i => f (v i)) a = f (FreeGroup.lift v a) := by
  induction a using FreeGroup.induction_on with
  | one => simp
  | of i => simp
  | inv_of i h => simp
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

/-- A single signed permutation construction for every model. -/
theorem sufficient {Q : Type} [Group Q] [Fintype Q] (v : α → Q)
    (rel : ∀ b, FreeGroup.lift v (R b) = 1) (seen : FreeGroup.lift v w ≠ 1)
    (hd : Fintype.card Q ≤ d) (even : Even d)
    (H : Subgroup (End K (Fin d → K))ˣ)
    (hp : ∀ σ, permRep K d σ ∈ H) (hf : ∀ A, flip K A ∈ H) :
    ∃ u : Letter α → (End K (Fin d → K))ˣ, (∀ i, u i ∈ H) ∧
      ∀ b, (FreeGroup.lift u (system R w b)).val =
        if negative b then -1 else 1 := by
  obtain ⟨ρ,A,disj,size⟩ := packed_action hd _ seen
  obtain ⟨p,y,fit⟩ := flips even _ A disj size
  let f := (permRep K d).comp ρ
  let u : Letter α → (End K (Fin d → K))ˣ :=
    Sum.elim (fun i => f (v i)) (Sum.elim (fun i => permRep K d (p i)) (fun i => flip K (y i)))
  refine ⟨u, ?_, ?_⟩
  · rintro (i|i|i)
    · exact hp _
    · exact hp _
    · exact hf _
  have act (a : FreeGroup α) : FreeGroup.lift (fun i => u (.inl i)) a = f (FreeGroup.lift v a) :=
    lift_comp f v a
  rintro (_|b)
  · change (FreeGroup.lift u (last w)).val = -1
    rw [eval_last]
    simp only [act]
    exact congrArg Units.val (fit K)
  · change (FreeGroup.lift u (old (R b))).val = 1
    rw [eval_old, act, rel, map_one, Units.val_one]

end RankFour.Visible
