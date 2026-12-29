import DimensionGrowth.Height
import DimensionGrowth.Reduction
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace DimensionGrowth
open Cardinal

universe u

private theorem iterPow_steps (q : Cardinal.{u}) (k : ℕ) :
    iterPow (2 ^ q) k = iterPow q (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 ^ iterPow (2 ^ q) k = 2 ^ iterPow q (k+1)
    rw [ih]

private theorem rising_bound {A : Type u} [LinearOrder A] (k : ℕ) {C : Type u}
    (f : (ℕ → A) → C) (hl : Local (k+1) f) (hp : Proper (k+1) f) :
    #A ≤ iterPow (#C) k := by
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
    change #A ≤ #C
    apply Cardinal.mk_le_of_injective (f := fun a : A => f (fun _ => a))
    intro a b h
    rcases lt_trichotomy a b with lt|eq|gt
    · exact (diff a b lt h).elim
    · exact eq
    · exact (diff b a gt h.symm).elim
  | succ k ih =>
    have h := ih (extension (k+1) f) (extension_local _ _)
      (extension_proper (Nat.succ_pos _) hl hp)
    rw [Cardinal.mk_set, iterPow_steps] at h
    exact h

theorem infinite_obstruction {A C : Type u} [LinearOrder A] [Infinite C] (k : ℕ)
    (h : iterPow (#C) k < #A) (c : Word A (k+1) → C) :
    ∃ x z, Run c (k+1) x z ∧ gap x z = k+1 := by
  let H := ULift.{u} (Set (Fin (k+1)))
  have hc : #(C × H) = #C := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hf : #H < ℵ₀ := Cardinal.mk_lt_aleph0
    exact Cardinal.mul_eq_left (aleph0_le_mk C)
      (hf.le.trans (aleph0_le_mk C)) (mk_ne_zero H)
  let f : (ℕ → A) → C × H := fun s =>
    (c (window (k+1) s), ULift.up (heights c (window (k+1) s)))
  have hl : Local (k+1) f := by
    intro s t he
    simp only [f,window_eq he]
  have np : ¬ Proper (k+1) f := by
    intro hp
    have hb := rising_bound k f hl hp
    rw [hc] at hb
    exact (not_le_of_gt h) hb
  unfold Proper at np
  push Not at np
  obtain ⟨s,hs,he⟩ := np
  have step : Next (window (k+1) s) (window (k+1) (tail s)) := ⟨s,hs,rfl,rfl⟩
  obtain ⟨z,hz⟩ := long_run step (congrArg Prod.fst he) (congrArg (fun p : C × H => ULift.down p.2) he)
  refine ⟨_,z,hz,le_antisymm (gap_le.mpr (Near.full _ _)) ?_⟩
  by_contra! lt
  obtain ⟨i,j,hi,hj,eq⟩ := gap_le.mp (Nat.le_of_lt_succ lt)
  exact (separated hz (by omega) ⟨0+i,by omega⟩ ⟨0+j,by omega⟩ (by dsimp; omega)).ne
    (eq 0 (by omega))

end DimensionGrowth
