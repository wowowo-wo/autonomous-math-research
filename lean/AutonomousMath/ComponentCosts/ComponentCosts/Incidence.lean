import ComponentCosts.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod

/-! Exclusion and incidence tests as groupcast requests. -/

namespace ComponentCosts

open Module

structure Tests (ι : Type) where
  excl : ι → ι → ι → Prop
  line : ι → ι → ι → Prop

variable {ι K W : Type} [Field K] [AddCommGroup W] [Module K W]

def Valid (T : Tests ι) (d e : ℕ) (V : ι → Submodule K W) : Prop :=
  (∀ i, finrank K (V i) = d) ∧
  (∀ i j k, T.excl i j k → Disjoint (V i) (V j ⊔ V k)) ∧
  (∀ i j k, T.line i j k → finrank K ↥(V i ⊔ V j ⊔ V k) ≤ 2 * d + e)

abbrev Witness (T : Tests ι) := ι ⊕ {x : ι × ι × ι // T.line x.1 x.2.1 x.2.2}

open Sum

def requests (T : Tests ι) : Witness T → Set (Witness T) → Prop
  | inl i, S => ∃ j k, T.excl i j k ∧ S = {inl j, inl k}
  | inr ⟨(i, j, k), _⟩, S => S = {inl i, inl j, inl k}

theorem valid_map {W' : Type} [AddCommGroup W'] [Module K W']
    {T : Tests ι} {d e : ℕ} {V : ι → Submodule K W}
    (f : W →ₗ[K] W') (hf : Function.Injective f) (h : Valid T d e V) :
    Valid T d e (fun i => (V i).map f) := by
  refine ⟨fun i => ?_, fun i j k he => ?_, fun i j k hl => ?_⟩
  · exact (Submodule.equivMapOfInjective f hf _).finrank_eq.symm.trans (h.1 i)
  · rw [← Submodule.map_sup]
    exact Submodule.disjoint_map hf (h.2.1 i j k he)
  · rw [← Submodule.map_sup, ← Submodule.map_sup,
      ← (Submodule.equivMapOfInjective f hf _).finrank_eq]
    exact h.2.2 i j k hl

variable [FiniteDimensional K W]

theorem extraWitness {d : ℕ} (P : Submodule K W) (h : d + finrank K P ≤ finrank K W) :
    ∃ Q : Submodule K W, finrank K Q = d ∧ Disjoint Q P := by
  obtain ⟨C, hc⟩ := P.exists_isCompl
  have := Submodule.finrank_add_eq_of_isCompl hc
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (show d ≤ finrank K C by omega)
  refine ⟨Submodule.span K (Set.range (C.subtype ∘ f)), ?_, hc.disjoint.symm.mono_left ?_⟩
  · rw [finrank_span_eq_card (hf.map' C.subtype C.ker_subtype), Fintype.card_fin]
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (f i).property

theorem valid_iff {T : Tests ι} {d e : ℕ} (hw : finrank K W = 3 * d + e) :
    (∃ V : ι → Submodule K W, Valid T d e V) ↔
    ∃ F : Witness T → Submodule K W, Fits (requests T) d F := by
  constructor
  · rintro ⟨V, h⟩
    have room (i j k : ι) (hl : T.line i j k) :
        ∃ Q : Submodule K W, finrank K Q = d ∧ Disjoint Q (V i ⊔ (V j ⊔ V k)) := by
      have b := h.2.2 i j k hl
      rw [sup_assoc] at b
      exact extraWitness _ (by omega)
    choose Q hq hd using room
    let F : Witness T → Submodule K W
      | inl i => V i
      | inr ⟨(i, j, k), hl⟩ => Q i j k hl
    refine ⟨F, ?_, ?_⟩
    · rintro (i | ⟨⟨i, j, k⟩, hl⟩)
      · exact h.1 i
      · exact hq i j k hl
    · rintro (i | ⟨⟨i, j, k⟩, hl⟩) S hr
      · obtain ⟨j, k, he, rfl⟩ := hr
        rw [iSup_insert, iSup_singleton]
        exact h.2.1 i j k he
      · change S = {inl i, inl j, inl k} at hr
        subst S
        rw [iSup_insert, iSup_insert, iSup_singleton]
        exact hd i j k hl
  · rintro ⟨F, h⟩
    refine ⟨fun i => F (inl i), fun i => h.1 _, fun i j k he => ?_, fun i j k hl => ?_⟩
    · have a := h.2 (inl i) {inl j, inl k} ⟨j, k, he, rfl⟩
      rwa [iSup_insert, iSup_singleton] at a
    · have a := h.2 (inr ⟨(i, j, k), hl⟩) {inl i, inl j, inl k} rfl
      rw [iSup_insert, iSup_insert, iSup_singleton, ← sup_assoc] at a
      have b := Submodule.finrank_add_finrank_le_of_disjoint a
      rw [h.1] at b
      change finrank K ↥(F (inl i) ⊔ F (inl j) ⊔ F (inl k)) ≤ 2 * d + e
      omega

end ComponentCosts
