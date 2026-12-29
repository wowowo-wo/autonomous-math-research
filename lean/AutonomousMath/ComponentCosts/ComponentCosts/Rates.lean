import ComponentCosts.Minrank
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace ComponentCosts
open Module

variable {ι K : Type} [Field K] [Finite ι] {U : ι → Set ι}

theorem blockFit_add {a b r s : ℕ} (h : BlockFit K U a r) (g : BlockFit K U b s) :
    BlockFit K U (a+b) (r+s) := by
  obtain ⟨V, hv, fv⟩ := blockFit_iff.mp h
  obtain ⟨W, hw, fw⟩ := blockFit_iff.mp g
  let e : ((Fin r → K) × (Fin s → K)) ≃ₗ[K] (Fin (r+s) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod])
  apply blockFit_iff.mpr
  refine ⟨fun i => ((V i).prod (W i)).map e.toLinearMap, ?_, ?_⟩
  · intro i
    rw [LinearEquiv.finrank_map_eq, ((V i).prodEquiv (W i)).finrank_eq, finrank_prod, hv, hw]
  · intro i T ht
    have hd : Disjoint ((V i).prod (W i))
        ((⨆ j ∈ T, V j).prod (⨆ j ∈ T, W j)) := by
      apply Submodule.disjoint_def.mpr
      intro x hx hx'
      exact Prod.ext (Submodule.disjoint_def.mp (fv i T ht) _ hx.1 hx'.1)
        (Submodule.disjoint_def.mp (fw i T ht) _ hx.2 hx'.2)
    refine (Submodule.disjoint_map (f := e.toLinearMap) e.injective hd).mono_right ?_
    refine iSup_le fun j => iSup_le fun hj => Submodule.map_mono ?_
    exact Submodule.prod_mono (le_iSup₂_of_le j hj le_rfl) (le_iSup₂_of_le j hj le_rfl)

noncomputable def fractional (K : Type) [Field K] {ι : Type} [Finite ι] (U : ι → Set ι) : ℝ :=
  sInf {q : ℝ | ∃ d r : ℕ, 0 < d ∧ BlockFit K U d r ∧ q = (r : ℝ)/d}

/-- Block sizes feasible at rate q, with zero adjoined. -/
def rateSizes (K : Type) [Field K] {ι : Type} [Finite ι] (U : ι → Set ι) (q : ℝ) :
    AddSubmonoid ℕ where
  carrier := {d | ∃ r : ℕ, BlockFit K U d r ∧ (r : ℝ) = q * d}
  zero_mem' := by
    refine ⟨0, blockFit_iff.mpr ⟨fun _ => ⊥, ?_, ?_⟩, by simp⟩
    · simp
    · simp
  add_mem' := by
    rintro a b ⟨r, hr, er⟩ ⟨s, hs, es⟩
    exact ⟨r+s, blockFit_add hr hs, by rw [Nat.cast_add, Nat.cast_add, er, es, mul_add]⟩

theorem mem_rateSizes {d : ℕ} {q : ℝ} (hd : 0 < d) :
    d ∈ rateSizes K U q ↔ ∃ r : ℕ, BlockFit K U d r ∧ (r : ℝ)/d = q := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [div_eq_iff hd']
  rfl

noncomputable def attainingSizes (K : Type) [Field K] {ι : Type} [Finite ι] (U : ι → Set ι) :
    AddSubmonoid ℕ := rateSizes K U (fractional K U)

theorem mem_attainingSizes {d : ℕ} (hd : 0 < d) :
    d ∈ attainingSizes K U ↔ ∃ r : ℕ, BlockFit K U d r ∧ (r : ℝ)/d = fractional K U :=
  mem_rateSizes hd

theorem fractional_of_unit_gap (n₀ : ℕ)
    (h : ∀ d : ℕ, 0 < d → BlockFit K U d (n₀*d+1) ∧ ∀ r, BlockFit K U d r → n₀*d ≤ r) :
    fractional K U = n₀ := by
  let S := {q : ℝ | ∃ d r : ℕ, 0 < d ∧ BlockFit K U d r ∧ q = (r : ℝ)/d}
  have lb : ∀ q ∈ S, (n₀ : ℝ) ≤ q := by
    rintro _ ⟨d, r, hd, hf, rfl⟩
    apply (le_div_iff₀ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)).mpr
    exact_mod_cast (h d hd).2 r hf
  change sInf S = n₀
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hp : 0 < n+1 := Nat.succ_pos _
    refine (csInf_le (s := S) ⟨(n₀ : ℝ), lb⟩ ⟨n+1, _, hp, (h _ hp).1, rfl⟩).trans ?_
    have hn' : (↑n + 1 : ℝ) ≠ 0 := (by exact_mod_cast hp : (0 : ℝ) < n+1).ne'
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      add_div, mul_div_cancel_right₀ _ hn']
    exact add_le_add_right hn.le _
  · exact le_csInf ⟨_, 1, _, Nat.one_pos, (h _ Nat.one_pos).1, rfl⟩ lb

theorem fractional_three
    (h : ∀ d : ℕ, 0 < d → BlockFit K U d (3*d+1) ∧ ∀ r, BlockFit K U d r → 3*d ≤ r) :
    fractional K U = 3 := by
  simpa using fractional_of_unit_gap 3 h

end ComponentCosts
