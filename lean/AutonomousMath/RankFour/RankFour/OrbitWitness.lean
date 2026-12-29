import RankFour.SignedPerm

/-! Coordinate representations of the signed permutation groups on a chosen block. -/

namespace RankFour.Signed

open Module Visible

variable {ι : Type} (b : ι → ℕ)

/-- In the representation on block t, each coordinate changes sign exactly
once in the full product. The other blocks act trivially. -/
theorem orbit_witness (L : List (Σ i, Fin (b i))) (hL : L.Nodup) (hl : ∀ x, x ∈ L)
    (t : ι) (K : Type) [Field K] (H : Subgroup (End K (Fin (b t) → K))ˣ)
    (hp : ∀ p, permRep K (b t) p ∈ H) (hf : ∀ A, flip K A ∈ H) :
    ∃ (u : (Σ i, Fin (b i)) → (End K (Fin (b t) → K))ˣ)
      (v : (∀ i, Equiv.Perm (Fin (b i))) → (End K (Fin (b t) → K))ˣ),
      (∀ i, u i ∈ H) ∧ (∀ p, v p ∈ H) ∧
      (∀ i, u i * u i = 1) ∧ (∀ i j, u i * u j = u j * u i) ∧
      (∀ p i, v p * u i = u (Equiv.sigmaCongrRight p i) * v p) ∧
      (L.map u).prod = -1 := by
  classical
  let c : Fin (b t) → (Σ i, Fin (b i)) := fun j => ⟨t,j⟩
  let u := fun i => flip K (Finset.univ.filter (fun j => c j = i))
  have act (i) (x : Fin (b t) → K) (j) :
      (u i).val x j = if c j = i then -x j else x j := by
    simp [u, flip_apply]
  refine ⟨u, fun p => permRep K (b t) (p t), fun _ => hf _, fun _ => hp _, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mul_inv_cancel (u i)
  · intro i j
    apply Units.ext
    apply LinearMap.ext
    intro x
    funext k
    change (u i).val ((u j).val x) k = (u j).val ((u i).val x) k
    simp only [act]
    split_ifs <;> rfl
  · intro p i
    apply Units.ext
    apply LinearMap.ext
    intro x
    funext k
    change (permRep K (b t) (p t)).val ((u i).val x) k =
      (u (Equiv.sigmaCongrRight p i)).val ((permRep K (b t) (p t)).val x) k
    have eq : c ((p t)⁻¹ k) = i ↔ c k = Equiv.sigmaCongrRight p i := by
      change (Equiv.sigmaCongrRight p).symm (c k) = i ↔ _
      exact (Equiv.sigmaCongrRight p).symm_apply_eq
    simp only [permRep_apply, act, eq]
  · apply Units.ext
    apply LinearMap.ext
    intro x
    funext j
    have full (l : List (Σ i, Fin (b i))) (h : l.Nodup) :
        (l.map u).prod.val x j = if c j ∈ l then -x j else x j := by
      induction l with
      | nil => simp
      | cons i l ih =>
        obtain ⟨hi, hl'⟩ := List.nodup_cons.mp h
        rw [List.map_cons, List.prod_cons]
        change (u i).val ((l.map u).prod.val x) j = _
        rw [act, ih hl']
        by_cases e : c j = i
        · simp [e, hi]
        · simp [e]
    change (L.map u).prod.val x j = -x j
    simp [full L hL, hl]

end RankFour.Signed
