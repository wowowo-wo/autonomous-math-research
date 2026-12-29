import IntervalLink.Interleaving

/- Adapted from the ComponentCosts package of preprint 020 by Ryo Fukano. -/

/-! Shift maps and genuine quotient interleavings. Only the active spaces
and relation spaces need to be monotone. All maps are at nonnegative times. -/

namespace IntervalLink.Linear

open Module
open scoped Classical

variable {X I K Y Z : Type} [Field K]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
  {R : I → Set X} {A : Levels I K Y} {B : Levels I K Z} {c : ℝ}

namespace Levels

variable (A : Levels I K Y) (i : I) (t : ℝ)

/-- The relation space restricted to active representatives. -/
abbrev relations := (A.rel i t).comap (A.act i t).subtype

abbrev Fiber := A.act i t ⧸ A.relations i t

abbrev project : A.act i t →ₗ[K] A.Fiber i t := (A.relations i t).mkQ

theorem project_eq (x y : A.act i t) :
    A.project i t x = A.project i t y ↔ x.val - y.val ∈ A.rel i t :=
  Submodule.Quotient.eq _

theorem project_zero (x : A.act i t) :
    A.project i t x = 0 ↔ x.val ∈ A.rel i t :=
  Submodule.Quotient.mk_eq_zero _

theorem project_surj : Function.Surjective (A.project i t) :=
  (A.relations i t).mkQ_surjective

end Levels

namespace ShiftMap

variable (f : ShiftMap R A B c) (i : I) (t : ℝ) (ht : 0 ≤ t)

def activeValue (x : A.act i t) : B.act i (c*t) :=
  ⟨f.app i t x, f.sends i t ht _ x.property⟩

/-- Representatives may fail to be linear before projection. -/
private def projected : A.act i t →ₗ[K] B.Fiber i (c*t) where
  toFun x := B.project i (c*t) (f.activeValue i t ht x)
  map_add' x y := by
    rw [← map_add, B.project_eq]
    exact f.add i t ht _ x.property _ y.property
  map_smul' a x := by
    rw [RingHom.id_apply, ← map_smul, B.project_eq]
    exact f.smul i t ht a _ x.property

/-- The linear map induced by a representative-level shift at one grade. -/
def onClasses : A.Fiber i t →ₗ[K] B.Fiber i (c*t) :=
  (A.relations i t).liftQ (f.projected i t ht) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    have e : f.projected i t ht x = f.projected i t ht 0 := by
      apply (B.project_eq _ _ (f.activeValue i t ht x) (f.activeValue i t ht 0)).mpr
      apply f.respects i t ht _ x.property _ (Submodule.zero_mem _)
      rw [sub_zero]
      exact hx
    exact e.trans (map_zero _))

theorem onClasses_project (x : A.act i t) :
    f.onClasses i t ht (A.project i t x) =
      B.project i (c*t) (f.activeValue i t ht x) := rfl

end ShiftMap

/-- Monotonicity along inclusions of ranges and increases of time. -/
structure Filtration (R : I → Set X) (A : Levels I K Y) : Prop where
  active : ∀ i j s t, 0 ≤ s → R i ⊆ R j → s ≤ t → A.act i s ≤ A.act j t
  relations : ∀ i j s t, 0 ≤ s → R i ⊆ R j → s ≤ t → A.rel i s ≤ A.rel j t

namespace Filtration

variable (ha : Filtration R A) {i j k : I} {s t u : ℝ}
  (hs : 0 ≤ s) (hij : R i ⊆ R j) (hst : s ≤ t)

/-- The inclusion of active subspaces descends to a transition map. -/
def transition : A.Fiber i s →ₗ[K] A.Fiber j t :=
  (A.relations i s).mapQ (A.relations j t)
    (Submodule.inclusion (ha.active i j s t hs hij hst))
    (fun _ hx => ha.relations i j s t hs hij hst hx)

theorem transition_project (x : A.act i s) :
    ha.transition hs hij hst (A.project i s x) =
      A.project j t ⟨x.val, ha.active i j s t hs hij hst x.property⟩ := rfl

theorem transition_id :
    ha.transition (i := i) (j := i) hs Set.Subset.rfl le_rfl = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := A.project_surj i s q
  rfl

theorem transition_comp (hjk : R j ⊆ R k) (htu : t ≤ u) :
    (ha.transition (hs.trans hst) hjk htu).comp (ha.transition hs hij hst) =
      ha.transition hs (hij.trans hjk) (hst.trans htu) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := A.project_surj i s q
  rfl

end Filtration

/-- A natural family of linear maps between the quotient vector spaces. -/
structure QuotientShift (ha : Filtration R A) (hb : Filtration R B) (hc : 0 ≤ c) where
  app : ∀ i t, 0 ≤ t → A.Fiber i t →ₗ[K] B.Fiber i (c*t)
  natural : ∀ i j s t (hs : 0 ≤ s) (hij : R i ⊆ R j) (hst : s ≤ t),
    (hb.transition (mul_nonneg hc hs) hij (mul_le_mul_of_nonneg_left hst hc)).comp
        (app i s hs) =
      (app j t (hs.trans hst)).comp (ha.transition hs hij hst)

variable {ha : Filtration R A} {hb : Filtration R B} {hc : 0 ≤ c}

/-- Descending the maps respects the two filtrations. -/
def ShiftMap.descend (f : ShiftMap R A B c)
    (ha : Filtration R A) (hb : Filtration R B) (hc : 0 ≤ c) :
    QuotientShift ha hb hc where
  app := f.onClasses
  natural i j s t hs hij hst := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := A.project_surj i s q
    rw [LinearMap.comp_apply, LinearMap.comp_apply, f.onClasses_project,
      hb.transition_project, ha.transition_project, f.onClasses_project, B.project_eq]
    exact f.natural i j s t hs hij hst x x.property

namespace QuotientShift

variable (F : QuotientShift ha hb hc)

/-- No linearity of the chosen section is required. -/
private noncomputable def pick (i : I) (t : ℝ) (ht : 0 ≤ t) (x : A.act i t) :
    B.act i (c*t) :=
  (B.project_surj i (c*t) (F.app i t ht (A.project i t x))).choose

private theorem project_pick (i : I) (t : ℝ) (ht : 0 ≤ t) (x : A.act i t) :
    B.project i (c*t) (F.pick i t ht x) = F.app i t ht (A.project i t x) :=
  (B.project_surj i (c*t) (F.app i t ht (A.project i t x))).choose_spec

private noncomputable def raw (i : I) (t : ℝ) (x : Y) : Z :=
  if h : 0 ≤ t ∧ x ∈ A.act i t then (F.pick i t h.1 ⟨x, h.2⟩).val else 0

private theorem raw_eq (i : I) (t : ℝ) (ht : 0 ≤ t) (x : Y) (hx : x ∈ A.act i t) :
    F.raw i t x = (F.pick i t ht ⟨x, hx⟩).val :=
  dite_eq_left ⟨ht, hx⟩

/-- Choose representatives on every active input and extend by zero
off the active subspaces. -/
noncomputable def representatives : ShiftMap R A B c where
  app := F.raw
  sends i t ht x hx := by
    rw [F.raw_eq i t ht x hx]
    exact (F.pick i t ht ⟨x, hx⟩).property
  zero i t ht := by
    rw [F.raw_eq i t ht 0 (Submodule.zero_mem _), ← B.project_zero, F.project_pick]
    exact (congrArg (F.app i t ht) (map_zero (A.project i t))).trans (map_zero _)
  add i t ht x hx y hy := by
    rw [F.raw_eq i t ht (x+y) ((A.act i t).add_mem hx hy),
      F.raw_eq i t ht x hx, F.raw_eq i t ht y hy]
    let u : A.act i t := ⟨x, hx⟩
    let v : A.act i t := ⟨y, hy⟩
    apply (B.project_eq _ _ (F.pick i t ht (u+v)) (F.pick i t ht u + F.pick i t ht v)).mp
    rw [F.project_pick, map_add, map_add, map_add, F.project_pick, F.project_pick]
  smul i t ht a x hx := by
    rw [F.raw_eq i t ht (a • x) ((A.act i t).smul_mem a hx), F.raw_eq i t ht x hx]
    let u : A.act i t := ⟨x, hx⟩
    apply (B.project_eq _ _ (F.pick i t ht (a • u)) (a • F.pick i t ht u)).mp
    rw [F.project_pick, map_smul, map_smul, map_smul, F.project_pick]
  respects i t ht x hx y hy h := by
    rw [F.raw_eq i t ht x hx, F.raw_eq i t ht y hy, ← B.project_eq,
      F.project_pick, F.project_pick]
    exact congrArg (F.app i t ht) ((A.project_eq _ _ _ _).mpr h)
  natural i j s t hs hij hst x hx := by
    let u : A.act i s := ⟨x, hx⟩
    let v : A.act j t := ⟨x, ha.active i j s t hs hij hst hx⟩
    let w : B.act j (c*t) := ⟨(F.pick i s hs u).val,
      hb.active i j _ _ (mul_nonneg hc hs) hij (mul_le_mul_of_nonneg_left hst hc)
        (F.pick i s hs u).property⟩
    rw [F.raw_eq i s hs x hx, F.raw_eq j t (hs.trans hst) x v.property]
    apply (B.project_eq _ _ w (F.pick j t (hs.trans hst) v)).mp
    have h := LinearMap.congr_fun (F.natural i j s t hs hij hst) (A.project i s u)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← F.project_pick,
      hb.transition_project, ha.transition_project] at h
    rw [F.project_pick]
    exact h

theorem representatives_project (i : I) (t : ℝ) (ht : 0 ≤ t) (x : A.act i t) :
    B.project i (c*t) (F.representatives.activeValue i t ht x) =
      F.app i t ht (A.project i t x) := by
  have h : F.representatives.activeValue i t ht x = F.pick i t ht x :=
    Subtype.ext (F.raw_eq i t ht x x.property)
  rw [h, F.project_pick]

theorem descend_representatives :
    F.representatives.descend ha hb hc = F := by
  have h : F.representatives.onClasses = F.app := by
    funext i t ht
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := A.project_surj i t q
    exact F.representatives_project i t ht x
  unfold ShiftMap.descend
  congr

end QuotientShift

theorem shiftMap_iff_quotient (ha : Filtration R A) (hb : Filtration R B) (hc : 0 ≤ c) :
    Nonempty (ShiftMap R A B c) ↔ Nonempty (QuotientShift ha hb hc) :=
  ⟨fun ⟨f⟩ => ⟨f.descend ha hb hc⟩, fun ⟨F⟩ => ⟨F.representatives⟩⟩

/-- The structure map from a grade to its double shift. -/
def Filtration.doubleShift (ha : Filtration R A) (hc : 1 ≤ c) (i : I) (t : ℝ)
    (ht : 0 ≤ t) : A.Fiber i t →ₗ[K] A.Fiber i (c*(c*t)) :=
  ha.transition ht Set.Subset.rfl ((le_mul_of_one_le_left ht hc).trans
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hc) ht) hc))

theorem ShiftMap.composite_iff (f : ShiftMap R A B c) (g : ShiftMap R B A c)
    (ha : Filtration R A) (hc : 1 ≤ c) (i : I) (t : ℝ) (ht : 0 ≤ t) :
    (g.onClasses i (c*t) (mul_nonneg (zero_le_one.trans hc) ht)).comp
      (f.onClasses i t ht) = ha.doubleShift hc i t ht ↔
    ∀ x ∈ A.act i t, g.app i (c*t) (f.app i t x) - x ∈ A.rel i (c*(c*t)) := by
  unfold Filtration.doubleShift
  constructor
  · intro h x hx
    have e := LinearMap.congr_fun h (A.project i t ⟨x,hx⟩)
    rw [LinearMap.comp_apply, f.onClasses_project, g.onClasses_project,
      ha.transition_project, A.project_eq] at e
    exact e
  · intro h
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := A.project_surj i t q
    rw [LinearMap.comp_apply, f.onClasses_project, g.onClasses_project,
      ha.transition_project, A.project_eq]
    exact h x x.property

/-- Interleavings formulated solely with equality and composition of
linear maps between quotient spaces. -/
def QuotientInterleaved (ha : Filtration R A) (hb : Filtration R B) (hc : 1 ≤ c) : Prop :=
  ∃ (F : QuotientShift ha hb (zero_le_one.trans hc))
    (G : QuotientShift hb ha (zero_le_one.trans hc)),
    (∀ i t (ht : 0 ≤ t),
      (G.app i (c*t) (mul_nonneg (zero_le_one.trans hc) ht)).comp (F.app i t ht) =
        ha.doubleShift hc i t ht) ∧
    (∀ i t (ht : 0 ≤ t),
      (F.app i (c*t) (mul_nonneg (zero_le_one.trans hc) ht)).comp (G.app i t ht) =
        hb.doubleShift hc i t ht)

theorem interleaved_iff_quotient (ha : Filtration R A) (hb : Filtration R B) (hc : 1 ≤ c) :
    Interleaved R A B c ↔ QuotientInterleaved ha hb hc := by
  have hc' := zero_le_one.trans hc
  constructor
  · rintro ⟨f,g,gf,fg⟩
    exact ⟨f.descend ha hb hc', g.descend hb ha hc',
      fun i t ht => (f.composite_iff g ha hc i t ht).mpr (gf i t ht),
      fun i t ht => (g.composite_iff f hb hc i t ht).mpr (fg i t ht)⟩
  · rintro ⟨F,G,GF,FG⟩
    refine ⟨F.representatives, G.representatives, ?_, ?_⟩
    · intro i t ht
      apply (F.representatives.composite_iff G.representatives ha hc i t ht).mp
      rw [← F.descend_representatives, ← G.descend_representatives] at GF
      exact GF i t ht
    · intro i t ht
      apply (G.representatives.composite_iff F.representatives hb hc i t ht).mp
      rw [← F.descend_representatives, ← G.descend_representatives] at FG
      exact FG i t ht

end IntervalLink.Linear
