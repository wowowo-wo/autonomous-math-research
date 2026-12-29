import CompletionSets.CenterPath

/-! # Greatest centers, with and without the original constraints

The two mixed triangle inequalities follow by combining a U edge
with the first or last edge of a walk. This justifies taking the
pointwise minimum of the two particular metrics U and free.
-/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*} {L U p : Table X} {r A : ℝ}

namespace Center

def clipped (L U : Table X) (r : ℝ) (x y : X) := min (U x y) (free L r x y)

/-- The two greatest centers at the same radius and their error comparison. -/
structure Extremes (L U : Table X) (r : ℝ) : Prop where
  unconstrained : Center L U r (free L r)
  largest : ∀ p, Center L U r p → ∀ x y, p x y ≤ free L r x y
  constrained : Center L U r (clipped L U r)
  fits : Fits L U (clipped L U r)
  largestInBox : ∀ p, Center L U r p → Fits L U p → ∀ x y, p x y ≤ clipped L U r x y
  improves : ∀ d, Fits L U d → ∀ x y, |clipped L U r x y - d x y| ≤ |free L r x y - d x y|

namespace Test

variable (h : Test L U r) (B : Sharp L U)
include h B

theorem left (x y z : X) : clipped L U r x z ≤ U x y + free L r y z := by
  apply sub_le_iff_le_add'.mp
  refine le_free ?_
  intro k a w
  cases w with
  | nil =>
    simp only [Nat.cast_zero,zero_mul,zero_add,sub_nonpos]
    exact min_le_left _ _
  | @cons _ v _ j b u =>
    have f : clipped L U r x z ≤ L x v + b + ((j+1:ℕ):ℝ)*r :=
      (min_le_right _ _).trans (le_of_test B h (Walk.cons x u))
    linarith only [B.mixed_left x y v,f]

theorem symmetry (x y : X) : clipped L U r x y = clipped L U r y x := by
  unfold clipped
  rw [B.top.1.symm x y,(h.center B).strict.symm x y]

theorem right (x y z : X) : clipped L U r x z ≤ free L r x y + U y z := by
  rw [h.symmetry B x z,B.top.1.symm y z,(h.center B).strict.symm x y,add_comm]
  exact h.left B z y x

theorem clipped_tri (x y z : X) :
    clipped L U r x z ≤ clipped L U r x y + clipped L U r y z := by
  unfold clipped
  rcases le_total (U x y) (free L r x y) with l|l <;>
    rcases le_total (U y z) (free L r y z) with m|m
  · rw [min_eq_left l,min_eq_left m]
    exact (min_le_left _ _).trans (B.top.1.tri x y z)
  · rw [min_eq_left l,min_eq_right m]
    exact h.left B x y z
  · rw [min_eq_right l,min_eq_left m]
    exact h.right B x y z
  rw [min_eq_right l,min_eq_right m]
  exact (min_le_right _ _).trans (h.tri B x y z)

theorem in_box : Fits L U (clipped L U r) := by
  have f := (h.center B).strict
  refine ⟨⟨⟨fun x y => le_min (B.top.1.nn _ _) (f.nn _ _),?_,h.symmetry B,h.clipped_tri B⟩,
    fun ne => lt_min (B.top.1.pos ne) (f.pos ne)⟩,?_⟩
  · intro x
    simp only [clipped,B.top.1.diag,f.diag,min_self]
  exact fun x y => ⟨le_min (B.top.2 x y).1 (h.above B x y),min_le_left _ _⟩

theorem constrained : Center L U r (clipped L U r) := by
  refine of_bounds h.nonneg (h.in_box B).1 ?_
  intro x y
  refine ⟨?_,(min_le_right _ _).trans (h.direct B x y)⟩
  apply sub_le_iff_le_add.mp
  exact le_min (sub_le_self _ h.nonneg) (sub_le_iff_le_add.mpr (h.lower _ _))

theorem extremes : Extremes L U r := by
  refine ⟨h.center B,fun _ hc => hc.greatest B,h.constrained B,h.in_box B,?_,?_⟩
  · exact fun _ hc hp x y => le_min (hp.2 x y).2 (hc.greatest B x y)
  intro d hd x y
  unfold clipped
  rcases le_total (free L r x y) (U x y) with l|l
  · rw [min_eq_right l]
  have a := (hd.2 x y).2
  rw [min_eq_left l,abs_of_nonneg (sub_nonneg.mpr a),
    abs_of_nonneg (sub_nonneg.mpr (a.trans l))]
  linarith only [l]
end Test

/-- A uniform bound on the width, possibly larger than the exact width. -/
structure Width (L U : Table X) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : ∀ x y, U x y ≤ L x y + A

def radius (L U : Table X) := sInf {r | Test L U r}

theorem Test.radius_le (h : Test L U r) : radius L U ≤ r :=
  csInf_le (s := {r | Test L U r}) ⟨0,fun _ hb => hb.nonneg⟩ h

theorem Width.test (B : Sharp L U) (w : Width L U A) : Test L U A :=
  (of_bounds w.nonneg B.top.1 (fun x y =>
    ⟨le_add_of_nonneg_right w.nonneg,w.bound x y⟩)).test B

theorem Width.optimal (B : Sharp L U) (w : Width L U A) : Test L U (radius L U) := by
  have ne : {r | Test L U r}.Nonempty := ⟨A,w.test B⟩
  refine ⟨le_csInf ne fun _ hb => hb.nonneg,?_⟩
  intro x y k a g
  have pos : 0 < (k:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  rw [← sub_le_iff_le_add',mul_comm,← div_le_iff₀ pos]
  refine le_csInf ne ?_
  intro r h
  rw [div_le_iff₀ pos,mul_comm,sub_le_iff_le_add']
  exact h.path g

theorem Test.width (h : Test L U r) : Width L U (2*r) := by
  refine ⟨by linarith only [h.nonneg],?_⟩
  intro x y
  have t := h.path (Walk.edge L x y)
  rw [Nat.cast_one] at t
  linarith only [t]

end Center

open Center

theorem Sharp.centers (B : Sharp L U) (h : Center L U r p) : Extremes L U r :=
  (h.test B).extremes B

/-- At the least uniform error both greatest centers exist. The constrained
one improves the free one separately on each pair for every completion. -/
theorem Sharp.minimax (B : Sharp L U) (w : Width L U A) :
    IsLeast {r | ∃ p, Center L U r p} (radius L U) ∧ Extremes L U (radius L U) := by
  have t := w.optimal B
  refine ⟨⟨⟨_,t.center B⟩,?_⟩,t.extremes B⟩
  rintro _ ⟨_,h⟩
  exact (h.test B).radius_le

theorem Sharp.constrained_minimax (B : Sharp L U) (w : Width L U A) :
    IsLeast {r | ∃ p, Center L U r p ∧ Fits L U p} (radius L U) := by
  obtain ⟨least,h⟩ := B.minimax w
  refine ⟨⟨_,h.constrained,h.fits⟩,?_⟩
  rintro _ ⟨_,c,_⟩
  exact least.2 ⟨_,c⟩

/-- Each walk gives a lower bound on the minimax radius. Include zero
explicitly to allow even the empty ground set. -/
def Center.deficits (L U : Table X) : Set ℝ :=
  {t | t = 0 ∨ ∃ x y k a, Walk L x y k a ∧ t = (U x y - a)/((k:ℝ)+1)}

theorem Sharp.path_radius (B : Sharp L U) (w : Width L U A) :
    IsLUB (deficits L U) (radius L U) := by
  have h := w.optimal B
  constructor
  · rintro t (rfl|⟨x,y,k,a,u,rfl⟩)
    · exact h.nonneg
    have p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) k) zero_lt_one
    rw [div_le_iff₀ p,mul_comm,sub_le_iff_le_add']
    exact h.path u
  intro t ht
  apply Test.radius_le
  refine ⟨ht (Or.inl rfl),?_⟩
  intro x y k a u
  have p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) k) zero_lt_one
  rw [← sub_le_iff_le_add',mul_comm,← div_le_iff₀ p]
  exact ht (Or.inr ⟨x,y,k,a,u,rfl⟩)

end
end CompletionSets
