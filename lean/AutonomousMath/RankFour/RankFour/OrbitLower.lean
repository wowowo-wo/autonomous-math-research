import RankFour.JointSigns
import RankFour.OrbitSum

/-! Odd subsets account for all joint eigenspaces. Grouping them by
the number selected in each block gives the exact numerical obstruction. -/

namespace RankFour.Signed

open Module

variable {X K E : Type} [Field K] [AddCommGroup E] [Module K E]

private theorem eval_signs [DecidableEq X] {u : X → (End K E)ˣ}
    {T : Finset X} {x : E} (hx : x ∈ joint u T) (L : List X) :
    (L.map u).prod.val x =
      (-1 : K) ^ (L.filter (fun i => decide (i ∈ T))).length • x := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, Units.val_mul, mul_apply_eq_comp,
      ih, map_smul, mem_joint.mp hx, List.filter_cons]
    by_cases h : i ∈ T <;> simp [h, pow_succ]

private theorem no_even [FiniteDimensional K E] (two : (2 : K) ≠ 0)
    (u : X → (End K E)ˣ) (L : List X) (nd : L.Nodup) (all : ∀ i, i ∈ L)
    (prod : (L.map u).prod = -1) (T : Finset X) (ht : ¬Odd T.card) :
    finrank K (joint u T) = 0 := by
  classical
  suffices joint u T = ⊥ by simp [this]
  apply eq_bot_iff.mpr
  intro x hx
  have h := eval_signs hx L
  have card : (L.filter (fun i => decide (i ∈ T))).length = T.card := by
    rw [← List.toFinset_card_of_nodup (nd.filter _)]
    congr 1
    ext i
    simp [all i]
  rw [prod, card, ((Nat.even_or_odd T.card).resolve_right ht).neg_one_pow, one_smul] at h
  change -x = x at h
  exact (smul_eq_zero.mp (show (2 : K) • x = 0 by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact h)).resolve_left two

variable {ι : Type} [Fintype ι] (b : ι → ℕ)

theorem orbit_lower [FiniteDimensional K E] (two : (2 : K) ≠ 0)
    (S : AddSubmonoid ℕ) (h : ∀ i k, Odd k → (b i).choose k ∈ S)
    (L : List (Σ i, Fin (b i))) (nd : L.Nodup) (all : ∀ i, i ∈ L)
    (u : (Σ i, Fin (b i)) → (End K E)ˣ)
    (v : (∀ i, Equiv.Perm (Fin (b i))) → (End K E)ˣ)
    (sq : ∀ i, u i * u i = 1) (comm : ∀ i j, u i * u j = u j * u i)
    (hp : ∀ p i, v p * u i = u (Equiv.sigmaCongrRight p i) * v p)
    (prod : (L.map u).prod = -1) : finrank K E ∈ S := by
  rw [← joint_sum two u sq comm]
  exact orbit_sum b S h _ (no_even two u L nd all prod)
    (fun p T => joint_congr u _ (v p) (hp p) T)

end RankFour.Signed
