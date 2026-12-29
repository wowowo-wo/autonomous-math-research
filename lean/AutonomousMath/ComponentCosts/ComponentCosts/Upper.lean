import ComponentCosts.Vertex

/-! The mandatory pair relations are supplemented by a basis of the
column space of a fitting matrix, placed on the base observation. -/

namespace ComponentCosts.Gadget

open Vertex Module
open scoped Classical

noncomputable section

namespace UpperProof

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : ι → Set ι} {q : ℝ}
  {K : Type} [Field K] {d : ℕ}

private def edge (K : Type) [Field K] (d : ℕ) (x y : Vertex ι) :
    (Fin d → K) →ₗ[K] (Vertex ι → Fin d → K) :=
  LinearMap.single K (fun _ : Vertex ι => Fin d → K) x -
    LinearMap.single K (fun _ : Vertex ι => Fin d → K) y

private def liftCore (K : Type) [Field K] (d : ℕ) :
    (ι → Fin d → K) →ₗ[K] (Vertex ι → Fin d → K) :=
  ∑ j, (edge K d (core j) root).comp (LinearMap.proj j)

private theorem lift_apply (v : ι → Fin d → K) :
    liftCore K d v = ∑ j, delta (core j) root (v j) := by
  rw [liftCore, LinearMap.sum_apply]
  rfl

private theorem basis_mem {A B L : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (b : Basis L K A) (f : A →ₗ[K] B)
    {P : Submodule K B} (h : ∀ l, f (b l) ∈ P) (x : A) : f x ∈ P := by
  have hle : Submodule.span K (Set.range b) ≤ P.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact h l
  exact hle (b.mem_span x)

omit [Fintype ι] in
private theorem flip {x y : Vertex ι} {w : Fin d → K}
    {P : Submodule K (Vertex ι → Fin d → K)} (h : delta x y w ∈ P) : delta y x w ∈ P := by
  simpa only [delta, neg_sub] using P.neg_mem h

omit [Fintype ι] in
private theorem chain {x y z : Vertex ι} {w : Fin d → K}
    {P : Submodule K (Vertex ι → Fin d → K)}
    (h : delta x y w ∈ P) (g : delta y z w ∈ P) : delta x z w ∈ P := by
  simpa only [delta, sub_add_sub_cancel] using P.add_mem h g

section
omit [Fintype ι] [DecidableEq ι]

private theorem min_one (hq : 1 < q) : 1 ≤ min q 2 := le_min hq.le one_lt_two.le

private theorem len_ge (hq : 1 < q) {x y : Vertex ι} (ne : x ≠ y) :
    1 ≤ length q x y := by
  have h := min_one hq
  have h' : min q 2 ≤ q * min q 2 := le_mul_of_one_le_left (zero_le_one.trans h) hq.le
  unfold length
  rw [ite_eq_right ne]
  split_ifs
  exacts [h.trans h', le_rfl, h]

private theorem len_nonneg (hq : 1 < q) (x y : Vertex ι) : 0 ≤ length q x y := by
  by_cases ne : x = y
  · simp [length, ne]
  · exact zero_le_one.trans (len_ge hq ne)

private theorem len_swap (x y : Vertex ι) : length q x y = length q y x := by
  unfold length
  simp only [eq_comm, or_comm]

private theorem len_core (i : ι) : length q (core i) root ≤ min q 2 := by
  simp [length, arrow]

private theorem len_fan (v : {x : Vertex ι // x ≠ hub}) :
    length q (fst (.fan v)) (snd (.fan v)) = q * min q 2 := by
  simp [fst, snd, length, Ne.symm v.property]

private theorem len_test (i : ι) : length q (fst (.test i)) (snd (.test i)) = 1 := by
  simp [fst, snd, length, arrow]

private theorem len_left (i : ι) : length q (fst (.left i)) (snd (.left i)) = 1 := by
  simp [fst, snd, length, arrow]

private theorem len_right (i : ι) : length q (fst (.right i)) (snd (.right i)) = 1 := by
  simp [fst, snd, length, arrow]

end

private structure Available (U : ι → Set ι) (q : ℝ)
    (M : End K (ι → Fin d → K)) (a : Query ι) (t : ℝ)
    (P : Submodule K (Vertex ι → Fin d → K)) : Prop where
  paid : ∀ p : Pair ι, fst p ∈ obs U a → snd p ∈ obs U a →
    length q (fst p) (snd p) ≤ t → ∀ w : Fin d → K, delta (fst p) (snd p) w ∈ P
  base : baseSet ⊆ obs U a → min q 2 ≤ t →
    ∀ v ∈ LinearMap.range M, liftCore K d v ∈ P

variable {M : End K (ι → Fin d → K)} {a : Query ι} {t : ℝ}
  {P : Submodule K (Vertex ι → Fin d → K)}

private theorem via_side (av : Available U q M a t P) (ht : 1 ≤ t)
    (hb : baseSet ⊆ obs U a) (j : ι) (hj : side j ∈ obs U a) (w : Fin d → K) :
    delta (core j) root w ∈ P := by
  have l := av.paid (.left j) (hb (Or.inr (Or.inl rfl))) hj
    ((len_left j).le.trans ht) w
  have r := av.paid (.right j) hj (hb (Or.inr (Or.inr ⟨j, rfl⟩)))
    ((len_right j).le.trans ht) w
  exact flip (chain l r)

/-- Isolate the desired block of a fitting column. Every other nonzero
block has the two paid edges through its side vertex. -/
private theorem recover (hq : 1 < q) (av : Available U q M a t P) (ht : q ≤ t)
    (hb : baseSet ⊆ obs U a)
    (diag : ∀ i x, M (Pi.single i x) i = x)
    (off : ∀ i j, j ∈ U i → ∀ x, M (Pi.single j x) i = 0)
    (i : ι) (know : ∀ j, knows U i j → side j ∈ obs U a) (w : Fin d → K) :
    delta (core i) root w ∈ P := by
  let v := M (Pi.single i w)
  let F (j : ι) := delta (core j) root (v j)
  have total : ∑ j, F j ∈ P := by
    rw [show ∑ j, F j = liftCore K d v from (lift_apply v).symm]
    exact av.base hb ((min_le_left q 2).trans ht) v ⟨_, rfl⟩
  have rest : ∑ j ∈ Finset.univ.erase i, F j ∈ P := by
    apply P.sum_mem
    intro j hj
    by_cases unknown : i ∈ U j
    · simp [F, v, off j i unknown, delta]
    · exact via_side av (hq.le.trans ht) hb j
        (know j ⟨(Finset.mem_erase.mp hj).1, unknown⟩) (v j)
  rw [← Finset.add_sum_erase _ F (Finset.mem_univ i)] at total
  have hi : F i ∈ P := by simpa only [add_sub_cancel_right] using P.sub_mem total rest
  simpa only [F, v, diag] using hi

private theorem near (hq : 1 < q) (av : Available U q M a t P) (ht : q ≤ t)
    (hb : baseSet ⊆ obs U a)
    (know : ∀ i, probe i ∈ obs U a → ∀ j, knows U i j → side j ∈ obs U a)
    (diag : ∀ i x, M (Pi.single i x) i = x)
    (off : ∀ i j, j ∈ U i → ∀ x, M (Pi.single j x) i = 0)
    {x y : Vertex ι} (hx : x ∈ obs U a) (hy : y ∈ obs U a)
    (arr : arrow x y) (w : Fin d → K) : delta x y w ∈ P := by
  have h := hq.le.trans ht
  obtain ⟨i, (rfl | rfl), (rfl | rfl)⟩ := arr
  · exact av.paid (.test i) hx hy ((len_test i).le.trans h) w
  · exact av.paid (.left i) hx hy ((len_left i).le.trans h) w
  · have tp := av.paid (.test i) (hb (Or.inr (Or.inl rfl))) hy
      ((len_test i).le.trans h) w
    exact chain (recover hq av ht hb diag off i (know i hy) w) tp
  · exact flip (av.paid (.right i) hy hx ((len_right i).le.trans h) w)

private theorem far (av : Available U q M a t P) (ht : q * min q 2 ≤ t)
    (hb : baseSet ⊆ obs U a) {x : Vertex ι} (hx : x ∈ obs U a) (w : Fin d → K) :
    delta hub x w ∈ P := by
  by_cases h : x = hub
  · simp [delta, h]
  · exact av.paid (.fan ⟨x,h⟩) (hb (Or.inl rfl)) hx
      ((len_fan ⟨x,h⟩).le.trans ht) w

private theorem regular (hq : 1 < q)
    (diag : ∀ i x, M (Pi.single i x) i = x)
    (off : ∀ i j, j ∈ U i → ∀ x, M (Pi.single j x) i = 0)
    (hb : baseSet ⊆ obs U a)
    (know : ∀ i, probe i ∈ obs U a → ∀ j, knows U i j → side j ∈ obs U a)
    {x y : Vertex ι} (hx : x ∈ obs U a) (hy : y ∈ obs U a) (w : Fin d → K)
    (av : Available U q M a (q * length q x y) P) : delta x y w ∈ P := by
  by_cases h : x = y
  · simp [delta, h]
  have hq0 := zero_le_one.trans hq.le
  have t : q ≤ q * length q x y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (len_ge hq h) hq0
  by_cases arr : arrow x y ∨ arrow y x
  · rcases arr with arr | arr
    · exact near hq av t hb know diag off hx hy arr w
    · exact flip (near hq av t hb know diag off hy hx arr w)
  · have hmin : min q 2 ≤ length q x y := by
      rw [length, ite_eq_right h, ite_eq_right arr]
      split
      · exact le_mul_of_one_le_left (zero_le_one.trans (min_one hq)) hq.le
      · exact le_rfl
    have ht := mul_le_mul_of_nonneg_left hmin hq0
    exact chain (flip (far av ht hb hx w)) (far av ht hb hy w)

private theorem complete (hq : 1 < q)
    (diag : ∀ i x, M (Pi.single i x) i = x)
    (off : ∀ i j, j ∈ U i → ∀ x, M (Pi.single j x) i = 0)
    {x y : Vertex ι} (hx : x ∈ obs U a) (hy : y ∈ obs U a) (w : Fin d → K)
    (av : Available U q M a (q * length q x y) P) : delta x y w ∈ P := by
  cases a with
  | single v =>
    have ex : x = v := hx
    have ey : y = v := hy
    simp [delta, ex, ey]
  | paid p =>
    have h : length q (fst p) (snd p) ≤ q * length q (fst p) (snd p) :=
      le_mul_of_one_le_left (len_nonneg hq _ _) hq.le
    have hp : fst p ∈ obs U (.paid p) := by simp [obs]
    have hp' : snd p ∈ obs U (.paid p) := by simp [obs]
    simp only [obs, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [delta]
    · exact av.paid p hp hp' h w
    · exact flip (av.paid p hp hp' (by rw [len_swap (snd p) (fst p)]; exact h) w)
    · simp [delta]
  | base =>
    apply regular hq diag off (a := .base) Set.Subset.rfl _ hx hy w av
    intro i hi
    simp [obs, baseSet] at hi
  | ask k =>
    apply regular hq diag off (a := .ask k) (fun _ h => Or.inl h) _ hx hy w av
    intro i hi j hj
    have eq : i = k := by simpa [obs, baseSet] using hi
    subst i
    exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  | sides s =>
    apply regular hq diag off (a := .sides s) (fun _ h => Or.inl h) _ hx hy w av
    intro i hi
    simp [obs, baseSet] at hi
  | full =>
    exact regular hq diag off (a := .full) (Set.subset_univ _) (fun _ _ _ _ => trivial)
      hx hy w av

end UpperProof

open UpperProof

/-- A fitting matrix buys all unpaid demands at a cost equal to its rank.
The remaining cost is one full block per mandatory pair. -/
theorem upper {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → Set ι)
    (hu : ∀ i, i ∉ U i) {q : ℝ} (hq : 1 < q) (K : Type) [Field K] (d r : ℕ)
    (h : ∃ s, Fintype.card (Pair ι)*d+s ≤ r ∧ BlockFit K U d s) :
    Test (obs U) (length q) q K d r := by
  obtain ⟨s, cost, M, diag, off, rank⟩ := h
  -- BlockFit uses the classical equality decision for the message indices.
  have diag' : ∀ i x, M (Pi.single i x) i = x := by
    intro i x
    convert diag i x using 3
  have off' : ∀ i j, j ∈ U i → ∀ x, M (Pi.single j x) i = 0 := by
    intro i j hj x
    by_cases hij : j = i
    · exact (hu i (hij ▸ hj)).elim
    · convert off i j hj x using 3
  let a := Pi.basisFun K (Fin d)
  let b := finBasis K (LinearMap.range M)
  let L := (Pair ι × Fin d) ⊕ Fin (finrank K (LinearMap.range M))
  let query : L → Query ι := Sum.elim (fun p => .paid p.1) (fun _ => .base)
  let birth : L → ℝ := Sum.elim (fun p => length q (fst p.1) (snd p.1))
    (fun _ => min q 2)
  let v : L → Vertex ι → Fin d → K :=
    Sum.elim (fun p => delta (fst p.1) (snd p.1) (a p.2))
      (fun i => liftCore K d (b i).val)
  refine ⟨L, inferInstance, query, birth, v, ?_, ?_, ?_, ?_⟩
  · simp only [L, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_le_add_left rank _).trans cost
  · rintro (⟨p,j⟩ | l)
    · exact len_nonneg hq _ _
    · exact zero_le_one.trans (min_one hq)
  · rintro (⟨p,j⟩ | l) P gen
    · exact gen (fst p) (by simp [query, obs]) (snd p) (by simp [query, obs]) le_rfl (a j)
    · change liftCore K d (b l).val ∈ P
      rw [lift_apply]
      apply P.sum_mem
      intro i _
      exact gen (core i) (Or.inr (Or.inr ⟨i,rfl⟩)) root (Or.inr (Or.inl rfl))
        (len_core i) _
  · intro i x hx y hy w P active
    apply UpperProof.complete hq diag' off' hx hy w
    constructor
    · intro p hp hp' ht u
      apply basis_mem a (edge K d (fst p) (snd p)) _ u
      intro j
      apply active (.inl (p,j)) _ ht
      change {fst p, snd p} ⊆ obs U i
      exact Set.insert_subset_iff.mpr ⟨hp, Set.singleton_subset_iff.mpr hp'⟩
    · intro hb ht z hz
      apply basis_mem b ((liftCore K d).comp (LinearMap.range M).subtype) _ ⟨z,hz⟩
      intro j
      exact active (.inr j) hb ht

end

end ComponentCosts.Gadget
