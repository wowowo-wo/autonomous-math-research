import RankFour.SignedPerm

/-! A permutation with enough disjoint pairs gives the negative identity
as three conjugated commutators. The same choices work in every field. -/

namespace RankFour.Visible

def twist {G : Type} [Group G] (g p y : G) := p * (g * y * g⁻¹ * y⁻¹) * p⁻¹

variable {d : ℕ}

private theorem place (g : Equiv.Perm (Fin d)) (A : Finset (Fin d))
    (disj : Disjoint A (A.map g.toEmbedding))
    (B : Finset (Fin d)) (even : Even B.card) (size : B.card ≤ 2*A.card) :
    ∃ (p : Equiv.Perm (Fin d)) (y : Finset (Fin d)),
      Disjoint y (y.map g.toEmbedding) ∧ (y ∪ y.map g.toEmbedding).map p.toEmbedding = B := by
  obtain ⟨r, hr⟩ := even
  obtain ⟨y, sub, hy⟩ := Finset.exists_subset_card_eq (show r ≤ A.card by omega)
  have dj : Disjoint y (y.map g.toEmbedding) :=
    disj.mono sub (Finset.map_subset_map.mpr sub)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq (y ∪ y.map g.toEmbedding) B
    (by rw [Finset.card_union_of_disjoint dj, Finset.card_map, hy, hr])
  exact ⟨p, y, dj, hp⟩

private theorem partition (hd : Even d) (r : ℕ) (size : d ≤ 6*r) :
    ∃ B C D : Finset (Fin d),
      (Even B.card ∧ B.card ≤ 2*r) ∧ (Even C.card ∧ C.card ≤ 2*r) ∧
      (Even D.card ∧ D.card ≤ 2*r) ∧ Disjoint B C ∧ Disjoint (B ∪ C) D ∧
      B ∪ C ∪ D = Finset.univ := by
  obtain ⟨m, hm⟩ := hd
  let U : Finset (Fin d) := Finset.univ
  have hu : U.card = d := by simp [U]
  obtain ⟨B, hB, h1⟩ := Finset.exists_subset_card_eq (show 2 * min m r ≤ U.card by omega)
  have h2 := Finset.card_sdiff_of_subset hB
  obtain ⟨C, hC, h3⟩ := Finset.exists_subset_card_eq
    (show 2 * min (m - r) r ≤ (U \ B).card by omega)
  have dj : Disjoint B C := Finset.disjoint_left.mpr fun _ b c =>
    (Finset.mem_sdiff.mp (hC c)).2 b
  have sub : B ∪ C ⊆ U := Finset.subset_univ _
  have h4 := Finset.card_sdiff_of_subset sub
  rw [Finset.card_union_of_disjoint dj] at h4
  refine ⟨B, C, U \ (B ∪ C), ⟨⟨min m r, by omega⟩, by omega⟩,
    ⟨⟨min (m-r) r, by omega⟩, by omega⟩, ⟨⟨m-2*r, by omega⟩, by omega⟩, dj,
    Finset.disjoint_left.mpr (fun _ b c => (Finset.mem_sdiff.mp c).2 b), ?_⟩
  exact Finset.union_sdiff_of_subset sub

variable (K : Type) [Field K]

private theorem conjugate (g : Equiv.Perm (Fin d)) (A : Finset (Fin d)) :
    permRep K d g * flip K A * (permRep K d g)⁻¹ = flip K (A.map g.toEmbedding) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  apply LinearMap.ext
  intro x
  funext i
  change (permRep K d g).val ((flip K A).val x) i =
    (flip K (A.map g.toEmbedding)).val ((permRep K d g).val x) i
  simp only [permRep_apply, flip_apply, Finset.mem_map_equiv]
  rfl

private theorem join (A B : Finset (Fin d)) (h : Disjoint A B) :
    flip K A * flip K B = flip K (A ∪ B) := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  funext i
  change (flip K A).val ((flip K B).val x) i = (flip K (A ∪ B)).val x i
  by_cases a : i ∈ A
  · simp [flip_apply, a, Finset.disjoint_left.mp h a]
  · simp [flip_apply, a]

private theorem placed (g p : Equiv.Perm (Fin d)) (y B : Finset (Fin d))
    (disj : Disjoint y (y.map g.toEmbedding))
    (eq : (y ∪ y.map g.toEmbedding).map p.toEmbedding = B) :
    twist (permRep K d g) (permRep K d p) (flip K y) = flip K B := by
  rw [twist, conjugate, flip_inv, join K _ _ disj.symm, Finset.union_comm, conjugate, eq]

theorem flips (hd : Even d) (g : Equiv.Perm (Fin d)) (A : Finset (Fin d))
    (disj : Disjoint A (A.map g.toEmbedding)) (size : d ≤ 6*A.card) :
    ∃ (p : Fin 3 → Equiv.Perm (Fin d)) (y : Fin 3 → Finset (Fin d)),
      ∀ (K : Type) [Field K],
      let t := fun i => twist (permRep K d g) (permRep K d (p i)) (flip K (y i))
      t 0 * t 1 * t 2 = -1 := by
  obtain ⟨B, C, D, hb, hc, hd', hbc, hcd, cover⟩ := partition hd A.card size
  obtain ⟨p, x, hx, ex⟩ := place g A disj B hb.1 hb.2
  obtain ⟨q, y, hy, ey⟩ := place g A disj C hc.1 hc.2
  obtain ⟨r, z, hz, ez⟩ := place g A disj D hd'.1 hd'.2
  refine ⟨![p, q, r], ![x, y, z], ?_⟩
  intro F _
  change twist (permRep F d g) (permRep F d p) (flip F x) *
    twist (permRep F d g) (permRep F d q) (flip F y) *
    twist (permRep F d g) (permRep F d r) (flip F z) = -1
  rw [placed F g p x B hx ex, placed F g q y C hy ey, placed F g r z D hz ez,
    join F _ _ hbc, join F _ _ hcd, cover]
  apply Units.ext
  apply LinearMap.ext
  intro v
  funext i
  change (flip F (Finset.univ : Finset (Fin d))).val v i = -v i
  simp [flip_apply]

end RankFour.Visible
