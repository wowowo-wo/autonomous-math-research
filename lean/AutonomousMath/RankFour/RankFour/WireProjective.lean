import RankFour.WireLift
import RankFour.ProjectiveLower

/-! The rank-d projective analogue of splitting and contracting. -/

namespace RankFour.Wiring
open Module
open scoped InnerProductSpace

variable {ι D : Type} {U : ι → Set ι} (w : Wiring U D)
  {K V : Type} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
  [FiniteDimensional K V] {d n : ℕ}

def Ortho (K : Type) [RCLike K] {J : Type} (U : J → Set J) (d n : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace K V)
    (_ : FiniteDimensional K V) (S : J → Submodule K V),
    finrank K V = n ∧ (∀ i, finrank K (S i) = d) ∧
    ∀ i j, j ∈ U i → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x,y⟫_K = 0

private theorem three (S : Submodule K V)
    (dim : 4 * finrank K S ≤ finrank K V) :
    ∃ A : Fin 3 → Submodule K V,
      (∀ i, finrank K (A i) = finrank K S) ∧ (∀ i, A i ≤ S.orthogonal) ∧
      ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, ⟪x,y⟫_K = 0 := by
  let E := PiLp 2 (fun _ : Fin 3 => ↥S)
  let u : E ≃ₗ[K] (Fin 3 → ↥S) := WithLp.linearEquiv 2 K _
  have le : finrank K E ≤ finrank K S.orthogonal := by
    rw [u.finrank_eq, finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have := S.finrank_add_finrank_orthogonal
    omega
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp le
  let e := (stdOrthonormalBasis K E).equiv (stdOrthonormalBasis K f.range)
    (finCongr (LinearMap.finrank_range_of_inj hf).symm)
  let J (i : Fin 3) := u.symm.toLinearMap.comp (LinearMap.single K (fun _ => ↥S) i)
  let M (i : Fin 3) := S.orthogonal.subtype.comp (f.range.subtype.comp
    (e.toLinearEquiv.toLinearMap.comp (J i)))
  refine ⟨fun i => LinearMap.range (M i), ?_, ?_, ?_⟩
  · intro i
    apply LinearMap.finrank_range_of_inj
    intro x y h
    have eq : J i x = J i y := e.injective (Subtype.ext (Subtype.ext h))
    have eq' := congrArg (fun z => u z i) eq
    simpa [J] using eq'
  · rintro i _ ⟨x,rfl⟩
    exact (e (J i x)).val.property
  · rintro i j ne _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change ⟪e (J i x),e (J j y)⟫_K = 0
    rw [e.inner_map_map, PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro k _
    change ⟪u (J i x) k,u (J j y) k⟫_K = 0
    by_cases h : k = i
    · subst k
      simp [J, Pi.single_eq_of_ne ne]
    · simp [J, Pi.single_eq_of_ne h]

theorem ortho_lift (dim : 4*d ≤ n) (h : Ortho K U d n) :
    Ortho K w.adj d n := by
  obtain ⟨V,_,_,_,S,size,rank,orth⟩ := h
  choose A hA sub diff using fun i => three (S i) (by rw [rank,size]; exact dim)
  refine ⟨V,inferInstance,inferInstance,inferInstance, w.extend S A,size,?_,?_⟩
  · rintro ⟨j,b|k⟩
    · exact rank _
    · exact (hA _ _).trans (rank _)
  · refine w.extend_rel S A S A
      (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, ⟪x,y⟫_K = 0) orth ?_ ?_ diff
    · exact fun i k x hx y hy => (Submodule.mem_orthogonal _ _).mp (sub i k hy) x hx
    · exact fun i k x hx y hy => (Submodule.mem_orthogonal' _ _).mp (sub i k hx) y hy

omit [FiniteDimensional K V] in
theorem of_orthogonality {S : ι → Submodule K V}
    (rank : ∀ i, finrank K (S i) = d)
    (orth : ∀ i j, j ∈ U i → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x,y⟫_K = 0) :
    Fits (Single U) d S := by
  refine ⟨rank,?_⟩
  rintro i W (rfl : W = U i)
  have sub : (⨆ j ∈ U i, S j) ≤ (S i).orthogonal := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact fun y hy => (Submodule.mem_orthogonal _ _).mpr
      fun x hx => orth _ _ hj x hx y hy
  apply Submodule.disjoint_def.mpr
  exact fun x hx hy => (inner_self_eq_zero (𝕜 := K)).mp
    ((Submodule.mem_orthogonal _ _).mp (sub hy) x hx)

theorem ortho_contract (h : Ortho K w.adj d (4*d)) : Ortho K U d (4*d) := by
  obtain ⟨V,_,_,_,S,dim,rank,orth⟩ := h
  have fit := of_orthogonality rank orth
  obtain ⟨P,hP,same⟩ := w.contract dim fit
  refine ⟨V,inferInstance,inferInstance,inferInstance,P,dim,hP.1,?_⟩
  intro i j hj
  obtain ⟨z,rfl,rfl⟩ := w.covers _ _ hj
  rw [same,same]
  exact orth _ _ (show a (w.rev z) false ∈ w.adj (a z false) from ⟨rfl,rfl,rfl⟩)

end RankFour.Wiring
