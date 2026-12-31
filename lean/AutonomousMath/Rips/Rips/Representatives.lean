import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rips
open Finset Classical
noncomputable section
variable {X : Type} {m : ℕ}

def pre (π : Fin m → X → X) (i : Fin m) : X → X :=
  if i.val = 0 then id else π ⟨i.val-1, by omega⟩

theorem pre_zero (π : Fin (m+1) → X → X) : pre π 0 = id := by simp [pre]

theorem pre_succ (π : Fin (m+1) → X → X) (i : Fin m) :
    pre π i.succ = π i.castSucc := by simp [pre,Fin.castSucc]; rfl

variable [Fintype X] [LinearOrder X] (f : Fin m → X → X)

def rep (i : Fin m) (x : X) : X :=
  (univ.filter fun y => f i y = f i x).min' ⟨x,by simp⟩

theorem label_rep (i : Fin m) (x : X) : f i (rep f i x) = f i x :=
  (mem_filter.mp (min'_mem (univ.filter fun y => f i y = f i x) ⟨x,by simp⟩)).2

theorem rep_le (i : Fin m) (x y : X) (h : f i y = f i x) : rep f i x ≤ y :=
  min'_le (univ.filter fun z => f i z = f i x) y (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem rep_eq_iff (i : Fin m) (x y : X) : rep f i x = rep f i y ↔ f i x = f i y := by
  constructor
  · intro h
    rw [← label_rep f i x,h,label_rep f i y]
  · intro h
    exact le_antisymm (rep_le f i x _ ((label_rep f i y).trans h.symm))
      (rep_le f i y _ ((label_rep f i x).trans h))

theorem rep_card (i : Fin m) (U : Finset X) :
    (U.image (rep f i)).card = (U.image (f i)).card := by
  have inj : Set.InjOn (f i) (U.image (rep f i)) := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [label_rep f i a,label_rep f i b,rep_eq_iff f i a b]
    exact id
  rw [← card_image_of_injOn inj,image_image]
  simp [Function.comp_def,label_rep f]

variable (nested : ∀ i j : Fin m, i ≤ j → ∀ x y, f i x = f i y → f j x = f j y)
include nested

theorem rep_later (i j : Fin m) (hij : i ≤ j) (x : X) :
    rep f j (rep f i x) = rep f j x :=
  (rep_eq_iff f j _ _).mpr (nested i j hij _ _ (label_rep f i x))

theorem rep_earlier (i j : Fin m) (hij : i ≤ j) (x : X) :
    rep f i (rep f j x) = rep f j x :=
  le_antisymm (rep_le f i _ _ rfl)
    (rep_le f j x _ ((nested i j hij _ _ (label_rep f i _)).trans (label_rep f j x)))

theorem changed_bound :
    (∑ i : Fin m, ((univ.image (pre (rep f) i)).filter fun x => rep f i x ≠ x).card) ≤
      Fintype.card X := by
  let A := fun i : Fin m => (univ.image (pre (rep f) i)).filter fun x => rep f i x ≠ x
  have sep (i j : Fin m) (h : i < j) : Disjoint (A i) (A j) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    apply (mem_filter.mp hx).2
    rw [pre,ite_eq_right (show j.val ≠ 0 by omega)]
    exact rep_earlier f nested i _ (by change i.val ≤ j.val - 1; omega) y
  have pair : Set.PairwiseDisjoint (↑(univ : Finset (Fin m))) A := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with e|e
    · exact sep i j e
    · exact (sep j i e).symm
  change (∑ i, (A i).card) ≤ _
  rw [← card_biUnion pair]
  exact card_le_univ _

end
end Rips
