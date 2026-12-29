import CompletionSets.Shortcut
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-! # Simultaneous correction with vertex allowances -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}


def added (d : Table X) (c : X → ℝ) (x y : X) := d x y + c x + c y

structure Pass (L U d : Table X) (c : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ c x
  lo : ∀ x y, L x y ≤ added d c x y
  hi : ∀ x y, d x y ≤ added U c x y

variable {L U d : Table X} {c : X → ℝ}

namespace Pass
variable (h : Pass L U d c) (B : Sharp L U) (m : Pseudo d)
include h B m

theorem charge : Charge U (added d c) where
  base := B.top.1.toPseudo
  nn a b := add_nonneg (add_nonneg (m.nn a b) (h.nn a)) (h.nn b)
  symm a b := by simp only [added,m.symm a b]; ac_rfl
  combine a b e g := by
    have t := h.hi b e
    unfold added at *
    linarith only [t,m.tri a b e,m.tri a e g]

theorem inside : Between L (via U (added d c)) U := by
  refine fun x y => ⟨le_via (B.top.2 x y).1 ?_,(h.charge B m).direct _ _⟩
  intro a b
  unfold paid
  linarith only [h.lo a b,B.outer x a b y]

theorem close : Within (fun x y => c x + c y) d (via U (added d c)) := by
  intro x y
  constructor
  · apply sub_le_iff_le_add.mp
    refine le_via (by simpa only [sub_le_iff_le_add,added,add_assoc] using h.hi x y) ?_
    intro a b
    have q := h.hi x a
    have p := h.hi b y
    unfold paid added at *
    linarith only [q,p,m.tri x a b,m.tri x b y]
  simpa only [added,add_assoc] using (h.charge B m).edge x y

omit h B m in
theorem greatest {q : Table X} (mq : Pseudo q) (hq : Between L q U)
    (cost : Within (fun x y => c x + c y) d q) (x y : X) :
    q x y ≤ via U (added d c) x y := by
  refine le_via (hq x y).2 ?_
  intro a b
  unfold paid added
  linarith only [(hq x a).2,(hq b y).2,(cost a b).2,mq.tri x a b,mq.tri x b y]

theorem separated {δ : ℝ} (pos : 0 < δ) (hc : ∀ a b, a ≠ b → δ ≤ c a + c b) :
    Strict (via U (added d c)) := by
  refine ⟨(h.charge B m).pseudo,?_⟩
  intro x y ne
  refine (lt_min (B.top.1.pos ne) pos).trans_le (le_via (min_le_left _ _) ?_)
  intro a b
  by_cases e : a = b
  · subst b
    exact (min_le_left _ _).trans ((B.top.1.tri x a y).trans
      (add_le_add_left (le_add_of_nonneg_right ((h.charge B m).nn a a)) _))
  apply (min_le_right _ _).trans
  unfold paid added
  linarith only [hc a b e,m.nn a b,B.top.1.nn x a,B.top.1.nn b y]

omit m in
theorem finite [Finite X] (M : Strict d) : Strict (via U (added d c)) := by
  let := Fintype.ofFinite X
  refine ⟨(h.charge B M.toPseudo).pseudo,?_⟩
  intro x y ne
  obtain ⟨⟨a,b⟩,_,mn⟩ := Finset.exists_min_image Finset.univ
    (fun j : X × X => paid U (added d c) x j.1 j.2 y) ⟨(x,y), Finset.mem_univ _⟩
  have pos : 0 < paid U (added d c) x a b y := by
    unfold paid added
    by_cases e : a = b
    · subst b
      linarith only [B.top.1.pos ne,B.top.1.tri x a y,h.nn a,M.nn a a]
    linarith only [M.pos e,h.nn a,h.nn b,B.top.1.nn x a,B.top.1.nn b y]
  exact (lt_min (B.top.1.pos ne) pos).trans_le (le_via (min_le_left _ _)
    fun s t => (min_le_right _ _).trans (mn (s,t) (Finset.mem_univ _)))

end Pass

end
end CompletionSets
