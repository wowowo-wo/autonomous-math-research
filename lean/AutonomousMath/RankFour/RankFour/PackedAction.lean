import RankFour.Basic

/-! Repeated regular actions with disjoint pairs (x, gx).
The same action works for every nonidentity element of a finite group. -/

namespace RankFour.Signed

/-- For a maximal family of disjoint pairs, every moved point belongs to
the family of first coordinates or one of its two neighboring translates. -/
theorem disjoint_pairs {X : Type} [Fintype X] (p : Equiv.Perm X) (M : Finset X)
    (moved : ∀ x ∈ M, p x ≠ x) :
    ∃ A : Finset X, Disjoint A (A.map p.toEmbedding) ∧ M.card ≤ 3 * A.card := by
  classical
  let F := Finset.univ.filter (fun A : Finset X => Disjoint A (A.map p.toEmbedding))
  obtain ⟨A,ha,maximum⟩ := F.exists_max_image Finset.card ⟨∅, by simp [F]⟩
  have dis := (Finset.mem_filter.mp ha).2
  refine ⟨A,dis,?_⟩
  have cover : M ⊆ A ∪ A.map p.toEmbedding ∪ A.map p.symm.toEmbedding := by
    intro x hx
    by_contra outside
    simp only [Finset.mem_union, Finset.mem_map_equiv, Equiv.symm_symm,
      not_or] at outside
    obtain ⟨⟨nx,prev⟩,next⟩ := outside
    have ins : insert x A ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr ?_⟩
      intro y hy hz
      rw [Finset.mem_map_equiv] at hz
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (Finset.mem_insert.mp hz).elim
          (fun eq => moved y hx ((congrArg p eq).symm.trans (p.apply_symm_apply y))) prev
      · rcases Finset.mem_insert.mp hz with h|h
        · exact next ((show p x = y by rw [← h, p.apply_symm_apply]).symm ▸ hy)
        · exact Finset.disjoint_left.mp dis hy (Finset.mem_map_equiv.mpr h)
    exact (Finset.card_lt_card (Finset.ssubset_insert nx)).not_ge (maximum _ ins)
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have h' := Finset.card_union_le A (A.map p.toEmbedding)
  simp only [Finset.card_map] at h h'
  omega

private def repeated (Q : Type) [Group Q] (k t : ℕ) :
    Q →* Equiv.Perm ((Q × Fin k) ⊕ Fin t) where
  toFun g := Equiv.sumCongr (Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _)) (Equiv.refl _)
  map_one' := by
    ext x
    cases x <;> simp
  map_mul' g h := by
    ext x
    rcases x with ⟨a,i⟩ | b <;> simp [mul_assoc]

theorem packed_action {Q : Type} [Group Q] [Fintype Q] {d : ℕ} (hd : Fintype.card Q ≤ d) (g : Q) (hg : g ≠ 1) :
    ∃ ρ : Q →* Equiv.Perm (Fin d), ∃ A : Finset (Fin d),
      Disjoint A (A.map (ρ g).toEmbedding) ∧ d ≤ 6 * A.card := by
  classical
  let q := Fintype.card Q
  let k := d / q
  let t := d % q
  have qp : 0 < q := Fintype.card_pos
  have eq : q * k + t = d := Nat.div_add_mod d q
  have size : q ≤ q * k := Nat.le_mul_of_pos_right _ (Nat.div_pos hd qp)
  let e : ((Q × Fin k) ⊕ Fin t) ≃ Fin d :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_sum, Fintype.card_prod] using eq)
  let ρ := e.permCongrHom.toMonoidHom.comp (repeated Q k t)
  let M := (Finset.univ : Finset (Q × Fin k)).map
    (Function.Embedding.inl.trans e.toEmbedding)
  have moved : ∀ x ∈ M, ρ g x ≠ x := by
    intro x hx
    obtain ⟨⟨a,i⟩,_,rfl⟩ := Finset.mem_map.mp hx
    change (e.permCongr (repeated Q k t g)) (e (.inl (a,i))) ≠ e (.inl (a,i))
    rw [Equiv.permCongr_apply, e.symm_apply_apply, Ne, e.apply_eq_iff_eq]
    change ¬ (Sum.inl (g * a, i) : (Q × Fin k) ⊕ Fin t) = Sum.inl (a,i)
    simpa using hg
  obtain ⟨A,dis,cover⟩ := disjoint_pairs (ρ g) M moved
  refine ⟨ρ,A,dis,?_⟩
  have card : M.card = q*k := by simp [M, q]
  have rem : t < q := Nat.mod_lt _ qp
  omega

end RankFour.Signed
