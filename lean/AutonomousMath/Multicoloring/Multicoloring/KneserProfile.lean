import Multicoloring.Palette
import Multicoloring.Rates

/-! A common dimension formula for three models on the same undirected graph. -/
namespace Multicoloring.Kneser

open Module Wiring

variable {ι : Type} [Finite ι] {U : ι → Set ι} {r d n : ℕ} {M : AddSubmonoid ℕ}

def Profile (U : ι → Set ι) (r : ℕ) (M : AddSubmonoid ℕ) : Prop :=
  (∀ (K : Type) [Field K], ∀ d n : ℕ, BlockFit K U d n ↔ r*d < n ∨ (n = r*d ∧ d ∈ M)) ∧
  (∀ (K : Type) [RCLike K], ∀ d n : ℕ, Ortho K U d n ↔ r*d < n ∨ (n = r*d ∧ d ∈ M)) ∧
  ∀ d n : ℕ, Palette U d n ↔ r*d < n ∨ (n = r*d ∧ d ∈ M)

theorem block_of_ortho {K : Type} [RCLike K] (h : Ortho K U d n) : BlockFit K U d n := by
  obtain ⟨V,_,_,_,S,dim,rank,orth⟩ := h
  have fit := Wiring.of_orthogonality rank orth
  let e : V ≃ₗ[K] (Fin n → K) := LinearEquiv.ofFinrankEq _ _ (by simp [dim])
  apply blockFit_iff.mpr
  refine ⟨fun i => (S i).map e.toLinearMap,fun i => ?_,?_⟩
  · rw [LinearEquiv.finrank_map_eq, rank]
  · intro i T ht
    refine (Submodule.disjoint_map (f := e.toLinearMap) e.injective (fit.2 i T ht)).mono_right ?_
    exact iSup_le fun j => iSup_le fun hj => Submodule.map_mono (le_iSup₂_of_le j hj le_rfl)

theorem profile_of_bounds
    (lower : ∀ (K : Type) [Field K], ∀ d n : ℕ, BlockFit K U d n →
      r*d < n ∨ (n = r*d ∧ d ∈ M))
    (upper : ∀ d n : ℕ, r*d < n ∨ (n = r*d ∧ d ∈ M) → Palette U d n) :
    Profile U r M := by
  exact ⟨fun K _ d n => ⟨lower K d n,fun h => (upper d n h).block K⟩,
    fun K _ d n => ⟨fun h => lower K d n (block_of_ortho h),fun h => (upper d n h).ortho K⟩,
    fun d n => ⟨fun h => lower ℚ d n (h.block ℚ),upper d n⟩⟩

theorem Profile.rate (p : Profile U r M) (K : Type) [Field K] : fractional K U = r := by
  apply fractional_of_unit_gap
  intro d _
  refine ⟨(p.1 K d _).mpr (Or.inl (Nat.lt_succ_self _)),fun n h => ?_⟩
  rcases (p.1 K d n).mp h with lt|⟨eq,_⟩
  · exact lt.le
  · exact eq.ge

theorem Profile.sizes (p : Profile U r M) (K : Type) [Field K] : attainingSizes K U = M := by
  ext d
  by_cases z : d = 0
  · simp [z]
  have pos := Nat.pos_of_ne_zero z
  rw [mem_attainingSizes pos, p.rate]
  constructor
  · rintro ⟨n,h,eq⟩
    rw [div_eq_iff (Nat.cast_ne_zero.mpr z)] at eq
    have e : n = r*d := by exact_mod_cast eq
    exact ((p.1 K d n).mp h).resolve_left (by omega) |>.2
  · intro h
    refine ⟨r*d,(p.1 K d _).mpr (Or.inr ⟨rfl,h⟩),?_⟩
    rw [div_eq_iff (Nat.cast_ne_zero.mpr z), Nat.cast_mul]

end Multicoloring.Kneser
