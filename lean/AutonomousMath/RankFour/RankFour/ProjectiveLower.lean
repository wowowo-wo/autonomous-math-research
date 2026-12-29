import RankFour.CycleExtraction
import RankFour.UnitaryWords

/-! Orthogonality forces the invertible slopes to preserve the inner product. -/

namespace RankFour.CycleGraph.Data

open Module
open scoped InnerProductSpace

variable {I T : Type} (g : Data I T)

/-- Existence of a rank-d projective representation of the conflict graph
in ambient dimension n. Over the complex numbers use the Hermitian form. -/
def Projective (K : Type) [RCLike K] (d n : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace K V)
    (_ : FiniteDimensional K V) (S : g.Vertex → Submodule K V),
    finrank K V = n ∧ (∀ i, finrank K (S i) = d) ∧
    ∀ i j, j ∈ g.adj i → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x,y⟫_K = 0

variable {K : Type} [RCLike K] {d n : ℕ}

theorem projective_lower (h : g.Projective K d n) : 4 * d ≤ n := by
  obtain ⟨V,_,_,_,S,dim,rank,orth⟩ := h
  let L := LinearMap.lsum K (fun i => ↥(S (g.axis i))) K
    (fun i => (S (g.axis i)).subtype)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    funext i
    apply Subtype.ext
    apply (inner_self_eq_zero (𝕜 := K)).mp
    have e : ⟪(x i).val, ∑ j, (x j).val⟫_K = 0 := by
      change ⟪(x i).val, L x⟫_K = 0
      rw [hx, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single i] at e
    · exact e
    · intro j _ ne
      exact orth _ _ (g.axis_adj ne.symm) _ (x i).property _ (x j).property
    · simp
  have r := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype, dim] at r
  simpa [rank, Slot] using r

theorem projective_extract {E : Type} [NormedAddCommGroup E] [InnerProductSpace K E]
    [FiniteDimensional K E] (h : g.Projective K (finrank K E) (4 * finrank K E)) :
    ∃ v : I → (End K E)ˣ, (∀ i, v i ∈ Signed.isometries K E) ∧
      ∀ t, g.product v t = 1 := by
  obtain ⟨V,_,_,_,S,dim,rank,orth⟩ := h
  have fit : Fits (Single g.adj) (finrank K E) S := by
    refine ⟨rank,?_⟩
    rintro i U (rfl : U = g.adj i)
    have sub : (⨆ j ∈ g.adj i, S j) ≤ (S i).orthogonal := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      exact fun y hy => (Submodule.mem_orthogonal _ _).mpr
        fun x hx => orth _ _ hj x hx y hy
    apply Submodule.disjoint_def.mpr
    exact fun x hx hy => (inner_self_eq_zero (𝕜 := K)).mp
      ((Submodule.mem_orthogonal _ _).mp (sub hy) x hx)
  let e (i : Slot) := (stdOrthonormalBasis K E).equiv (stdOrthonormalBasis K (S (g.axis i)))
    (finCongr (rank _).symm)
  obtain ⟨v, hv, prod⟩ := g.extractWith (by norm_num) dim fit (fun i => (e i).toLinearEquiv)
  refine ⟨v, ?_, prod⟩
  intro j x y
  have ne : g.slot j ≠ g.slot j + 1 := (by decide : ∀ i : Slot, i ≠ i+1) _
  have adj : Magic.output true ∈ Magic.neighbors (Magic.output false) :=
    Or.inl ⟨rfl, by decide⟩
  have c := orth _ _ (g.cell_adj j adj) _ (hv j false x) _ (hv j true y)
  have same (i : Slot) (a b : E) : ⟪(e i a).val,(e i b).val⟫_K = ⟪a,b⟫_K :=
    (e i).inner_map_map _ _
  have diff {i k : Slot} (n : i ≠ k) (a b : E) :
      ⟪(e i a).val,(e k b).val⟫_K = 0 :=
    orth _ _ (g.axis_adj n) _ (e i a).property _ (e k b).property
  change ⟪(e (g.slot j) x).val - (e (g.slot j+1) ((v j).val x)).val,
    (e (g.slot j) y).val - (e (g.slot j+1) (-((v j).val y))).val⟫_K = 0 at c
  rw [inner_sub_left, inner_sub_right, inner_sub_right, same, diff ne, diff ne.symm,
      same, inner_neg_right, sub_zero, zero_sub, neg_neg] at c
  exact (sub_eq_zero.mp c).symm

end RankFour.CycleGraph.Data
