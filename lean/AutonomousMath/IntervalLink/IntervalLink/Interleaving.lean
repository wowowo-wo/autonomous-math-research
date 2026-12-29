import IntervalLink.Rows
import Mathlib.Tactic.Abel

/- Adapted from the ComponentCosts package of preprint 020 by Ryo Fukano. -/

/-! Interleavings on presentations. Representatives for a map on a quotient
can be picked independently at each grade. Linearity, naturality, and the
two composite identities are imposed only modulo the target relations. -/

namespace IntervalLink.Linear

open Module
open scoped Classical

variable {X I : Type} {K Y Z : Type} [Field K]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

/-- At a grade use the active subspace modulo the relation subspace. -/
structure Levels (I K Y : Type) [Field K] [AddCommGroup Y] [Module K Y] where
  act : I → ℝ → Submodule K Y
  rel : I → ℝ → Submodule K Y

/-- A free generating family with prescribed birth grades. -/
structure Frame {K Y : Type} [Field K] [AddCommGroup Y] [Module K Y]
    (R : I → Set X) (A : Levels I K Y) (J : Type) where
  basis : Basis J K Y
  place : J → I
  time : J → ℝ
  nonneg : ∀ j, 0 ≤ time j
  active : ∀ i t, 0 ≤ t → generated R K place time basis i t = A.act i t

variable (R : I → Set X) (A : Levels I K Y) (B : Levels I K Z) (c : ℝ)

/-- At every grade a linear map on classes, written using arbitrary
representatives in the active subspaces. -/
structure ShiftMap where
  app : I → ℝ → Y → Z
  sends : ∀ i t, 0 ≤ t → ∀ x ∈ A.act i t, app i t x ∈ B.act i (c*t)
  zero : ∀ i t, 0 ≤ t → app i t 0 ∈ B.rel i (c*t)
  add : ∀ i t, 0 ≤ t → ∀ x ∈ A.act i t, ∀ y ∈ A.act i t,
    app i t (x+y) - (app i t x + app i t y) ∈ B.rel i (c*t)
  smul : ∀ i t, 0 ≤ t → ∀ a : K, ∀ x ∈ A.act i t,
    app i t (a • x) - a • app i t x ∈ B.rel i (c*t)
  respects : ∀ i t, 0 ≤ t → ∀ x ∈ A.act i t, ∀ y ∈ A.act i t,
    x - y ∈ A.rel i t → app i t x - app i t y ∈ B.rel i (c*t)
  natural : ∀ i j s t, 0 ≤ s → R i ⊆ R j → s ≤ t → ∀ x ∈ A.act i s,
    app i s x - app j t x ∈ B.rel j (c*t)

def Interleaved : Prop :=
  ∃ (f : ShiftMap R A B c) (g : ShiftMap R B A c),
    (∀ i t, 0 ≤ t → ∀ x ∈ A.act i t,
      g.app i (c*t) (f.app i t x) - x ∈ A.rel i (c*(c*t))) ∧
    (∀ i t, 0 ≤ t → ∀ y ∈ B.act i t,
      f.app i (c*t) (g.app i t y) - y ∈ B.rel i (c*(c*t)))

variable {R A B c} {J : Type}

/-- Evaluation on a birth basis gives a *single* linear map for all grades. -/
noncomputable def lift (e : Frame R A J) (f : ShiftMap R A B c) : Y →ₗ[K] Z :=
  e.basis.constr K fun j => f.app (e.place j) (e.time j) (e.basis j)

theorem Frame.mem (e : Frame R A J) (j : J) :
    e.basis j ∈ A.act (e.place j) (e.time j) := by
  rw [← e.active _ _ (e.nonneg j)]
  exact generator_mem R K _ _ _ j _ _ ⟨Set.Subset.rfl,le_rfl⟩

theorem lift_correct (e : Frame R A J) (f : ShiftMap R A B c)
    (i : I) (t : ℝ) (ht : 0 ≤ t) (x : Y) (hx : x ∈ A.act i t) :
    lift e f x - f.app i t x ∈ B.rel i (c*t) := by
  let P : Submodule K Y := {
    carrier := {u | u ∈ A.act i t ∧ lift e f u - f.app i t u ∈ B.rel i (c*t)}
    zero_mem' := by
      refine ⟨Submodule.zero_mem _, ?_⟩
      rw [map_zero, zero_sub]
      exact Submodule.neg_mem _ (f.zero i t ht)
    add_mem' := by
      rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
      refine ⟨Submodule.add_mem _ ha hb, ?_⟩
      rw [map_add]
      have h := (B.rel i (c*t)).sub_mem ((B.rel i (c*t)).add_mem ha' hb')
        (f.add i t ht a ha b hb)
      convert h using 1
      abel
    smul_mem' := by
      rintro a b ⟨hb,hb'⟩
      refine ⟨Submodule.smul_mem _ a hb, ?_⟩
      rw [map_smul]
      have h := (B.rel i (c*t)).sub_mem ((B.rel i (c*t)).smul_mem a hb')
        (f.smul i t ht a b hb)
      rw [smul_sub] at h
      convert h using 1
      abel }
  have hP : A.act i t ≤ P := by
    rw [← e.active i t ht]
    apply generated_le
    intro j hj
    constructor
    · rw [← e.active i t ht]
      exact generator_mem R K _ _ _ j _ _ hj
    · unfold lift
      rw [Basis.constr_basis]
      exact f.natural _ _ _ _ (e.nonneg j) hj.1 hj.2 _ (e.mem j)
  exact (show x ∈ A.act i t ∧ _ from hP hx).2

theorem lift_sends (e : Frame R A J) (f : ShiftMap R A B c)
    (sub : ∀ i t, 0 ≤ t → B.rel i t ≤ B.act i t) (hc : 0 ≤ c)
    (i : I) (t : ℝ) (ht : 0 ≤ t) (x : Y) (hx : x ∈ A.act i t) :
    lift e f x ∈ B.act i (c*t) := by
  have h := sub _ _ (mul_nonneg hc ht) (lift_correct e f i t ht x hx)
  simpa only [sub_add_cancel] using
    (B.act i (c*t)).add_mem h (f.sends i t ht x hx)

theorem lift_rel (e : Frame R A J) (f : ShiftMap R A B c)
    (sub : ∀ i t, 0 ≤ t → A.rel i t ≤ A.act i t)
    (i : I) (t : ℝ) (ht : 0 ≤ t) (x : Y) (hx : x ∈ A.rel i t) :
    lift e f x ∈ B.rel i (c*t) := by
  have hx' := sub i t ht hx
  have hm := f.respects i t ht x hx' 0 (Submodule.zero_mem _) (by simpa using hx)
  have h := (B.rel i (c*t)).add_mem ((B.rel i (c*t)).add_mem
    (lift_correct e f i t ht x hx') hm) (f.zero i t ht)
  simpa only [sub_add_sub_cancel, sub_add_cancel] using h

theorem lift_retract {J' : Type} (e : Frame R A J) (e' : Frame R B J')
    (f : ShiftMap R A B c) (g : ShiftMap R B A c)
    (_sub : ∀ i t, 0 ≤ t → B.rel i t ≤ B.act i t) (hc : 0 ≤ c)
    (gf : ∀ i t, 0 ≤ t → ∀ x ∈ A.act i t,
      g.app i (c*t) (f.app i t x) - x ∈ A.rel i (c*(c*t)))
    (ht : ∀ j, e.time j = 0) (hz : ∀ i, A.rel i 0 = ⊥) :
    (lift e' g).comp (lift e f) = LinearMap.id := by
  apply e.basis.ext
  intro j
  have h := gf _ _ (e.nonneg j) _ (e.mem j)
  have h' := lift_correct e' g _ _ (mul_nonneg hc (e.nonneg j)) _
    (f.sends _ _ (e.nonneg j) _ (e.mem j))
  have a := (A.rel _ _).add_mem h' h
  rw [sub_add_sub_cancel] at a
  simp only [ht, mul_zero, hz, Submodule.mem_bot, sub_eq_zero] at a
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  have key : lift e f (e.basis j) = f.app (e.place j) 0 (e.basis j) := by
    unfold lift
    rw [Basis.constr_basis,ht]
  rw [key]
  exact a

end IntervalLink.Linear
