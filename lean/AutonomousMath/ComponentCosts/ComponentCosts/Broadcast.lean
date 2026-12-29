import ComponentCosts.Minrank

/-! Linear broadcast with unrestricted decoders.
The decoder need only be linear on the observations that actually occur. -/

namespace ComponentCosts

open Module
open scoped Classical

variable {K : Type} [Field K] {ι : Type} [Finite ι]
  {U : ι → Set ι} {d r : ℕ}

/-- A receiver does not know its own message or any message in U i.
These unavailable coordinates are replaced by zero. -/
noncomputable def sideInfo (K : Type) [Field K] {ι : Type}
    (U : ι → Set ι) (d : ℕ) (i : ι) : Module.End K (ι → Fin d → K) where
  toFun x j := if j ≠ i ∧ j ∉ U i then x j else 0
  map_add' x y := by
    funext j
    by_cases h : j ≠ i ∧ j ∉ U i <;> simp [h]
  map_smul' a x := by
    funext j
    by_cases h : j ≠ i ∧ j ∉ U i <;> simp [h]

/-- Enc is a single linear broadcast of r symbols. Each receiver has a
decoder, with no linearity assumption, correct for every input vector. -/
def LinearBroadcast (K : Type) [Field K] {ι : Type}
    (U : ι → Set ι) (d r : ℕ) : Prop :=
  ∃ enc : (ι → Fin d → K) →ₗ[K] (Fin r → K),
    ∃ dec : ι → (Fin r → K) × (ι → Fin d → K) → (Fin d → K),
      ∀ i x, dec i (enc x, sideInfo K U d i x) = x i

theorem linearize {X Y Z : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (a : X →ₗ[K] Y) (p : X →ₗ[K] Z) (f : Y → Z)
    (hf : ∀ x, f (a x) = p x) : ∃ g : Y →ₗ[K] Z, ∀ x, g (a x) = p x := by
  let b : LinearMap.range a →ₗ[K] Z := {
    toFun := fun y => f y.val
    map_add' := by
      rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      change f (a x + a y) = f (a x) + f (a y)
      rw [← map_add, hf, hf, hf, map_add]
    map_smul' := by
      rintro c ⟨_,x,rfl⟩
      change f (c • a x) = c • f (a x)
      rw [← map_smul, hf, hf, map_smul] }
  obtain ⟨g,hg⟩ := b.exists_extend
  refine ⟨g,fun x => ?_⟩
  exact (LinearMap.congr_fun hg (a.rangeRestrict x)).trans (hf x)

omit [Finite ι] in
private theorem sideInfo_single (i j : ι) (x : Fin d → K) :
    sideInfo K U d i (Pi.single j x) =
      if j ≠ i ∧ j ∉ U i then Pi.single j x else 0 := by
  funext k
  change (if k ≠ i ∧ k ∉ U i then (Pi.single j x : ι → Fin d → K) k else 0) = _
  by_cases h : k = j
  · subst k
    by_cases a : j ≠ i ∧ j ∉ U i <;> simp [a]
  · by_cases a : j ≠ i ∧ j ∉ U i <;> simp [a, Pi.single_eq_of_ne h]

theorem broadcast_iff (hu : ∀ i, i ∉ U i) :
    LinearBroadcast K U d r ↔ BlockFit K U d r := by
  constructor
  · rintro ⟨enc,dec,correct⟩
    have lift (i : ι) := linearize (enc.prod (sideInfo K U d i))
      (LinearMap.proj i) (dec i) (correct i)
    choose g hg using lift
    let D := LinearMap.pi fun i =>
      (g i).comp (LinearMap.inl K (Fin r → K) (ι → Fin d → K))
    have read (i : ι) (x : ι → Fin d → K) (h : sideInfo K U d i x = 0) :
        (D.comp enc) x i = x i := by
      change g i (enc x,0) = _
      rw [← h]
      exact hg i x
    refine ⟨D.comp enc,?_,?_,?_⟩
    · intro i x
      rw [read,Pi.single_eq_same]
      rw [sideInfo_single,ite_eq_right (fun h => h.1 rfl)]
    · intro i j hj x
      have hij : i ≠ j := by
        intro h
        subst j
        exact hu i hj
      rw [read,Pi.single_eq_of_ne hij]
      rw [sideInfo_single,ite_eq_right (fun h => h.2 hj)]
    · have le := Submodule.finrank_mono (LinearMap.range_comp_le_range enc D)
      exact le.trans ((LinearMap.finrank_range_le D).trans (by simp))
  · rintro ⟨M,diag,off,bound⟩
    have dim : finrank K (LinearMap.range M) ≤ finrank K (Fin r → K) := by
      simpa using bound
    obtain ⟨e,he⟩ := finrank_le_iff_exists_linearMap.mp dim
    obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    let enc := e.comp M.rangeRestrict
    let row (i : ι) : (ι → Fin d → K) →ₗ[K] (Fin d → K) := (LinearMap.proj i).comp M
    refine ⟨enc, fun i y => (g y.1).val i - M y.2 i,?_⟩
    intro i x
    have cancel :
        row i - (row i).comp (sideInfo K U d i) =
          (LinearMap.proj i : (ι → Fin d → K) →ₗ[K] (Fin d → K)) := by
      apply LinearMap.pi_ext
      intro j z
      change M (Pi.single j z) i - M (sideInfo K U d i (Pi.single j z)) i = (Pi.single j z : ι → Fin d → K) i
      rw [sideInfo_single]
      by_cases h : j = i
      · subst j
        rw [ite_eq_right (fun a => a.1 rfl), map_zero, Pi.zero_apply, sub_zero, diag, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (Ne.symm h)]
        by_cases hj : j ∈ U i
        · rw [ite_eq_right (fun a => a.2 hj), map_zero, Pi.zero_apply, sub_zero, off i j hj]
        · rw [ite_eq_left ⟨h,hj⟩, sub_self]
    change ((g.comp e) (M.rangeRestrict x)).val i - M (sideInfo K U d i x) i = x i
    rw [hg]
    exact LinearMap.congr_fun cancel x

end ComponentCosts
