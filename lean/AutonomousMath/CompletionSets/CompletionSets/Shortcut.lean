import CompletionSets.Envelope
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A direct formula using one distance from the second table -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

def paid (U f : Table X) (x a b y : X) := U x a + f a b + U b y
def options (U f : Table X) (x y : X) : Set ℝ :=
  {r | r = U x y ∨ ∃ a b, r = paid U f x a b y}
def via (U f : Table X) (x y : X) := sInf (options U f x y)

variable {U f : Table X}
theorem le_via {x y : X} {r : ℝ} (h : r ≤ U x y)
    (s : ∀ a b, r ≤ paid U f x a b y) : r ≤ via U f x y := by
  refine le_csInf ⟨_,Or.inl rfl⟩ ?_
  rintro _ (rfl|⟨a,b,rfl⟩)
  · exact h
  exact s a b

structure Charge (U f : Table X) : Prop where
  base : Pseudo U
  nn : ∀ a b, 0 ≤ f a b
  symm : ∀ a b, f a b = f b a
  combine : ∀ a b e g, f a g ≤ f a b + U b e + f e g

namespace Charge
variable (H : Charge U f)
include H
theorem floor (x y : X) : BddBelow (options U f x y) := by
  refine ⟨0,?_⟩
  rintro _ (rfl|⟨a,b,rfl⟩)
  · exact H.base.nn x y
  exact add_nonneg (add_nonneg (H.base.nn x a) (H.nn a b)) (H.base.nn b y)

theorem direct (x y : X) : via U f x y ≤ U x y := csInf_le (H.floor x y) (Or.inl rfl)
theorem step (x a b y : X) : via U f x y ≤ paid U f x a b y :=
  csInf_le (H.floor x y) (Or.inr ⟨a,b,rfl⟩)

theorem edge (x y : X) : via U f x y ≤ f x y := by
  simpa only [paid,H.base.diag,zero_add,add_zero] using H.step x x y y

theorem swap (x y : X) : via U f x y ≤ via U f y x := by
  apply le_via ((H.direct x y).trans_eq (H.base.symm x y))
  intro a b
  apply (H.step x b a y).trans_eq
  unfold paid
  rw [H.base.symm y a, H.base.symm b x, H.symm a b]
  ac_rfl

theorem tail (x y z : X) : via U f x z ≤ via U f x y + U y z := by
  apply sub_le_iff_le_add.mp
  refine le_via (sub_le_iff_le_add.mpr ((H.direct _ _).trans (H.base.tri _ _ _))) ?_
  intro a b
  unfold paid
  have q := H.step x a b z
  unfold paid at q
  linarith only [q,H.base.tri b y z]

theorem tri (x y z : X) : via U f x z ≤ via U f x y + via U f y z := by
  apply sub_le_iff_le_add'.mp
  apply le_via (sub_le_iff_le_add'.mpr (H.tail x y z))
  intro e g
  rw [sub_le_iff_le_add']
  apply sub_le_iff_le_add.mp
  refine le_via ?_ ?_
  · have h := H.step x e g z
    unfold paid at *
    linarith only [h,H.base.tri x y e]
  intro a b
  have h := H.step x a g z
  unfold paid at *
  linarith only [h,H.base.tri b y e,H.combine a b e g]

theorem pseudo : Pseudo (via U f) where
  nn x y := le_via (H.base.nn _ _) fun a b =>
    add_nonneg (add_nonneg (H.base.nn x a) (H.nn a b)) (H.base.nn b y)
  symm x y := le_antisymm (H.swap x y) (H.swap y x)
  diag x := le_antisymm ((H.direct _ _).trans_eq (H.base.diag x))
    (le_via (H.base.nn _ _) fun a b =>
      add_nonneg (add_nonneg (H.base.nn x a) (H.nn a b)) (H.base.nn b x))
  tri := H.tri
end Charge

end
end CompletionSets
