import RankFour.Basic

/-! A rank-d witness for the four graph planes, written in block coordinates.
The same spare space F can be used for every independent witness. -/

namespace RankFour.FourCycle

open Module

variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- The column blocks R and row blocks L fit an identity diagonal block.
The eight equalities encode annihilation in both orders against the four
planes (x, -Tx) with dual (f, -fT⁻¹). The last blocks use the spare space. -/
def Fits (A B C D : (End K E)ˣ) (F : Type) [AddCommGroup F] [Module K F] : Prop :=
  ∃ (L₀ L₁ L₂ L₃ R₀ R₁ R₂ R₃ : End K E) (J : F →ₗ[K] E) (Q : E →ₗ[K] F),
    L₀ = L₁ * A.val ∧ L₁ = L₂ * B.val ∧ L₂ = L₃ * C.val ∧ L₃ = L₀ * D.val ∧
    R₁ = A.val * R₀ ∧ R₂ = B.val * R₁ ∧ R₃ = C.val * R₂ ∧ R₀ = D.val * R₃ ∧
    L₀ * R₀ + L₁ * R₁ + L₂ * R₂ + L₃ * R₃ + J.comp Q = (1 : End K E)

variable (A B C D : (End K E)ˣ)

/-- Necessity when the four axes fill the ambient space. -/
theorem product_eq_one [FiniteDimensional K E] [Subsingleton F] (h : Fits A B C D F) :
    D * C * B * A = 1 := by
  obtain ⟨L₀,L₁,L₂,L₃,R₀,R₁,R₂,R₃,J,Q,h₀,h₁,h₂,h₃,g₁,g₂,g₃,_,diag⟩ := h
  have cyc : L₀ = L₀ * (D * C * B * A).val := by
    calc
      L₀ = ((L₀ * D.val) * C.val) * B.val * A.val := by rw [← h₃, ← h₂, ← h₁, ← h₀]
      _ = _ := by simp only [Units.val_mul, mul_assoc]
  have hJ : J.comp Q = 0 := by
    ext x
    simp only [LinearMap.comp_apply, Subsingleton.elim (Q x) 0, map_zero, LinearMap.zero_apply]
  have eq₁ : L₁ * R₁ = L₀ * R₀ := by rw [g₁, ← mul_assoc, ← h₀]
  have eq₂ : L₂ * R₂ = L₁ * R₁ := by rw [g₂, ← mul_assoc, ← h₁]
  have eq₃ : L₃ * R₃ = L₂ * R₂ := by rw [g₃, ← mul_assoc, ← h₂]
  rw [hJ, add_zero, eq₃, eq₂, eq₁] at diag
  have inj : Function.Injective L₀ := by
    apply LinearMap.injective_iff_surjective.mpr
    intro x
    refine ⟨R₀ x + R₀ x + R₀ x + R₀ x, ?_⟩
    simpa only [map_add, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self] using
      LinearMap.congr_fun diag x
  apply Units.ext
  ext x
  exact inj ((LinearMap.congr_fun cyc x).symm)

private theorem factor [FiniteDimensional K E] [FiniteDimensional K F]
    (M : End K E) (h : finrank K M.range ≤ finrank K F) :
    ∃ (J : F →ₗ[K] E) (Q : E →ₗ[K] F), J.comp Q = M := by
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp h
  obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨M.range.subtype.comp j, i.comp M.rangeRestrict, ?_⟩
  rw [← LinearMap.comp_assoc, LinearMap.comp_assoc i j M.range.subtype, hj]
  rfl

private theorem build (P : End K E)
    (fix : (D * C * B * A).val * P = P)
    (L : End K E) (scaled : L * (D * C * B * A).val = L)
    (J : F →ₗ[K] E) (Q : E →ₗ[K] F)
    (diag : L * P + L * P + L * P + L * P + J.comp Q = (1 : End K E)) :
    Fits A B C D F := by
  let L₃ := L * D.val
  let L₂ := L₃ * C.val
  let L₁ := L₂ * B.val
  let R₁ := A.val * P
  let R₂ := B.val * R₁
  let R₃ := C.val * R₂
  have l : L₁ * A.val = L := by
    simpa only [L₁,L₂,L₃,Units.val_mul,mul_assoc] using scaled
  have r : D.val * R₃ = P := by
    simpa only [R₁,R₂,R₃,Units.val_mul,mul_assoc] using fix
  refine ⟨L,L₁,L₂,L₃,P,R₁,R₂,R₃,J,Q,l.symm,rfl,rfl,rfl,rfl,rfl,rfl,r.symm,?_⟩
  have eq₁ : L₁ * R₁ = L * P := by rw [show R₁ = A.val * P from rfl, ← mul_assoc, l]
  have eq₂ : L₂ * R₂ = L₁ * R₁ := (mul_assoc _ _ _).symm
  have eq₃ : L₃ * R₃ = L₂ * R₂ := (mul_assoc _ _ _).symm
  rw [eq₃, eq₂, eq₁, diag]

/-- The dimension loss is the rank of product minus identity.
Involutivity makes the two fixed spaces pair nondegenerately. -/
theorem fits_of_involution [FiniteDimensional K E] [FiniteDimensional K F]
    (two : (2 : K) ≠ 0)
    (sq : (D * C * B * A).val * (D * C * B * A).val = 1)
    (dim : finrank K (LinearMap.range ((D * C * B * A).val - 1)) ≤ finrank K F) :
    Fits A B C D F := by
  let H := (D * C * B * A).val
  let t := (2 : K)⁻¹
  let P : End K E := t • (H + 1)
  have half (X : End K E) : t • (X + X) = X := by
    rw [← two_smul K, inv_smul_smul₀ two]
  have hp : H * P = P := by
    unfold P H
    rw [mul_smul_comm, mul_add, sq, mul_one, add_comm]
  have ph : P * H = P := by
    unfold P H
    rw [smul_mul_assoc, add_mul, sq, one_mul, add_comm]
  have pp : P * P = P := by
    change (t • (H + 1)) * P = P
    rw [smul_mul_assoc, add_mul, hp, one_mul, half]
  obtain ⟨J,Q,hJ⟩ := factor (F := F) (H - 1) dim
  apply build A B C D P hp (t • (t • P)) _ ((-t) • J) Q
  · rw [LinearMap.smul_comp, hJ, smul_mul_assoc, smul_mul_assoc, pp]
    have pair (X : End K E) : t • X + t • X = X := by rw [← smul_add, half]
    rw [pair, add_assoc (t • P) (t • t • P), pair, pair]
    unfold P
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, add_sub_sub_cancel, half]
  · rw [smul_mul_assoc, smul_mul_assoc, ph]


/-- Suffices for extraction from a subspace fit. The witness row is onto,
and only its action on the four summands is needed. -/
theorem product_of_rows [FiniteDimensional K E]
    (L : Fin 4 → End K E)
    (onto : ∀ y, ∃ x : Fin 4 → E, ∑ i, L i (x i) = y)
    (a : ∀ x, L 0 x = L 1 (A.val x))
    (b : ∀ x, L 1 x = L 2 (B.val x))
    (c : ∀ x, L 2 x = L 3 (C.val x))
    (d : ∀ x, L 3 x = L 0 (D.val x)) :
    D * C * B * A = 1 := by
  have inj : Function.Injective (L 0) := by
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    obtain ⟨x,h⟩ := onto y
    refine ⟨x 0 + D.val (C.val (B.val (x 1))) + D.val (C.val (x 2)) + D.val (x 3), ?_⟩
    rw [Fin.sum_univ_four, b, c, c, d, d, d] at h
    simpa only [map_add, add_assoc] using h
  apply Units.ext
  ext x
  apply inj
  change L 0 (D.val (C.val (B.val (A.val x)))) = L 0 x
  rw [← d, ← c, ← b, ← a]

end RankFour.FourCycle
