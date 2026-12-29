import Quasiflats.Net

/-! # An invariant subspace with its induced metric -/


namespace Quasiflats
noncomputable section
open Finset Equiv

namespace Action
variable {n : ℕ} {X : Type*} [Nonempty X] (A : Action n X)

/-- A positive answer to AHPZ Question 6.2 in coordinates on the subgroup.
The translation image contains a rectangular lattice. -/
theorem quasiflat (pr : A.Proper) (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    ∃ (S : Set X) (g : S → (Fin n → ℝ)) (T : L n → (Fin n → ℝ)),
      S.Nonempty ∧ (∀ v, A.act v '' S = S) ∧
      (∀ v (x y : S), A.act v x = y → g y = g x + T v) ∧
      (∀ u v, T (u+v) = T u + T v) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ z : L n, ∃ v, ∀ i, T v i = B * (z i : ℝ)) ∧
      (∀ x y : S, euclid (g x) (g y) ≤ 2 * Real.sqrt n * A.d x y ∧
        A.d x y ≤ 2 * Real.sqrt n * euclid (g x) (g y)) ∧
      ∀ y, ∃ x : S, euclid (g x) y ≤ δ := by
  obtain ⟨q,B,F,f,hq,hb,p,inj,add,grid,bil,dense⟩ := A.net pr hn hd
  let e := Equiv.ofInjective F inj
  refine ⟨Set.range F,f ∘ e.symm,fun v => f (q • v),Set.range_nonempty _,
    p.invariant,?_,?_,⟨B,hb,?_⟩,?_,?_⟩
  · intro v x y h
    simp only [Function.comp_apply]
    rw [←add]
    apply congrArg f
    apply inj
    have inverse (w : Set.range F) : F (e.symm w) = w := congrArg Subtype.val (e.apply_symm_apply w)
    rw [p,inverse,inverse,h]
  · intro u v
    simp only [nsmul_add,add]
  · intro z
    obtain ⟨v,h⟩ := grid z
    have m (k : ℕ) (i : Fin n) : f ((k+1) • v) i = ((k:ℝ)+1)*f v i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul,add, Pi.add_apply,ih,Nat.cast_succ]
        ring
    refine ⟨v,fun i => ?_⟩
    cases q with
    | zero => omega
    | succ k =>
      change f ((k+1) • v) i = B * (z i : ℝ)
      rw [m,h,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
  · intro x y
    have inv (w : Set.range F) : F (e.symm w) = w := congrArg Subtype.val (e.apply_symm_apply w)
    simpa only [inv,Function.comp_apply] using bil (e.symm x) (e.symm y)
  intro y
  obtain ⟨v,h⟩ := dense y
  exact ⟨e v,by simpa only [Function.comp_apply,e.symm_apply_apply] using h⟩

end Action

end
end Quasiflats
