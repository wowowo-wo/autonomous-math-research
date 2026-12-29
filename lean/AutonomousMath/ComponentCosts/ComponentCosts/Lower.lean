import ComponentCosts.Vertex

/-! A relation budget on the gadget pays for each two-point query separately.
All remaining relations together supply the columns of a fitting matrix. -/

namespace ComponentCosts.Gadget

open Module Vertex
open scoped Classical

variable {ι K L : Type} [Field K] {d : ℕ} {q : ℝ} {U : ι → Set ι}

private theorem distinct (p : Pair ι) : fst p ≠ snd p := by
  cases p with
  | fan a => exact Ne.symm a.property
  | test | left | right => simp [fst, snd]

private theorem pair_unique {p t : Pair ι} (h : obs U (.paid p) = obs U (.paid t)) :
    p = t := by
  change {fst p, snd p} = ({fst t, snd t} : Set (Vertex ι)) at h
  rw [Set.pair_eq_pair_iff] at h
  cases p <;> cases t <;> simp_all [fst, snd, Subtype.ext_iff]
  exact h.elim id (fun he => he.2.trans he.1)

private noncomputable def owner (U : ι → Set ι) (j : L → Query ι) (l : L) : Option (Pair ι) :=
  if h : ∃ p, obs U (j l) = obs U (.paid p) then some h.choose else none

private theorem owner_iff {j : L → Query ι} {l : L} {p : Pair ι} :
    owner U j l = some p ↔ obs U (j l) = obs U (.paid p) := by
  unfold owner
  split
  · rename_i h
    constructor
    · intro he
      rw [← Option.some.inj he]
      exact h.choose_spec
    · intro he
      exact congrArg some (pair_unique (h.choose_spec.symm.trans he))
  · rename_i h
    exact ⟨(fun he => by cases he), fun he => (h ⟨p, he⟩).elim⟩

private theorem pair_fill {S : Set (Vertex ι)} {p : Pair ι}
    (sub : S ⊆ obs U (.paid p)) {x y : Vertex ι} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    S = obs U (.paid p) := by
  apply sub.antisymm
  apply Set.pair_subset_iff.mpr
  have a := sub hx
  have b := sub hy
  simp only [obs, Set.mem_insert_iff, Set.mem_singleton_iff] at a b
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> first
    | exact ⟨hx,hy⟩
    | exact ⟨hy,hx⟩
    | exact (ne rfl).elim

variable [DecidableEq ι]

private def ValidAt (U : ι → Set ι) (q : ℝ) (j : L → Query ι)
    (s : L → ℝ) (v : L → Vertex ι → Fin d → K) : Prop :=
  ∀ l, ∀ P : Submodule K (Vertex ι → Fin d → K),
    (∀ x ∈ obs U (j l), ∀ y ∈ obs U (j l), length q x y ≤ s l →
      ∀ w : Fin d → K, delta x y w ∈ P) → v l ∈ P

private def Covers (U : ι → Set ι) (q : ℝ) (j : L → Query ι)
    (s : L → ℝ) (v : L → Vertex ι → Fin d → K) : Prop :=
  ∀ i, ∀ x ∈ obs U i, ∀ y ∈ obs U i, ∀ w : Fin d → K,
    ∀ P : Submodule K (Vertex ι → Fin d → K),
    (∀ l, obs U (j l) ⊆ obs U i → s l ≤ q * length q x y → v l ∈ P) → delta x y w ∈ P

variable {j : L → Query ι} {s : L → ℝ} {v : L → Vertex ι → Fin d → K}

private theorem paid_cost [Fintype L] (valid : ValidAt U q j s v) (cov : Covers U q j s v)
    (p : Pair ι) : d ≤ Fintype.card {l // owner U j l = some p} := by
  let B := {l // owner U j l = some p}
  let a : B → Fin d → K := fun l => v l.val (fst p)
  let W := Submodule.span K (Set.range a)
  have full : W = ⊤ := by
    apply top_unique
    intro w _
    let P := W.comap (LinearMap.proj (φ := fun _ : Vertex ι => Fin d → K) (fst p))
    have h : delta (fst p) (snd p) w ∈ P := by
      apply cov (.paid p) (fst p) (by simp [obs]) (snd p) (by simp [obs])
      intro l sub _
      by_cases he : owner U j l = some p
      · exact Submodule.subset_span (show v l (fst p) ∈ Set.range a from ⟨⟨l, he⟩, rfl⟩)
      · apply valid l
        intro x hx y hy _ z
        have eq : x = y := by
          by_contra ne
          exact he (owner_iff.mpr (pair_fill sub hx hy ne))
        simp [delta, eq]
    change delta (fst p) (snd p) w (fst p) ∈ W at h
    simpa [delta, Pi.single_eq_of_ne (distinct p)] using h
  have b : finrank K W ≤ Fintype.card B := finrank_range_le_card a
  rw [full, finrank_top, finrank_pi, Fintype.card_fin] at b
  exact b

omit [DecidableEq ι] in
private theorem no_paid_core (hq : 1 < q) {p : Pair ι} {i a : ι}
    (sub : obs U (.paid p) ⊆ obs U (.ask i)) (unk : ¬ knows U i a)
    {y : Vertex ι} (hx : core a ∈ obs U (.paid p)) (hy : y ∈ obs U (.paid p))
    (ne : core a ≠ y) (le : length q (core a) y ≤ q) : False := by
  cases p with
  | fan z =>
    simp [obs, fst, snd] at hx hy
    rcases hy with rfl | hy
    · have gt : q < q * min q 2 := by
        exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hq) (lt_min hq (by norm_num))
      exact gt.not_ge (by simpa [length] using le)
    · exact ne (hx.trans hy.symm)
  | test | left => simp [obs, fst, snd] at hx
  | right t =>
    simp [obs, fst, snd] at hx
    subst t
    have h := sub (show side a ∈ obs U (.paid (.right a)) by simp [obs, fst])
    simp [obs, baseSet, unk] at h

private def cores (K ι : Type) [Field K] (d : ℕ) :
    (Vertex ι → Fin d → K) →ₗ[K] (ι → Fin d → K) where
  toFun x i := x (core i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def mask (K : Type) [Field K] (d : ℕ) (U : ι → Set ι) (i : ι) :
    End K (ι → Fin d → K) where
  toFun x a := if knows U i a then 0 else x a
  map_add' x y := by
    funext a
    by_cases h : knows U i a <;> simp [h]
  map_smul' c x := by
    funext a
    by_cases h : knows U i a <;> simp [h]

private theorem mask_paid (hq : 1 < q) {p : Pair ι} {i : ι}
    (sub : obs U (.paid p) ⊆ obs U (.ask i))
    {x y : Vertex ι} (hx : x ∈ obs U (.paid p)) (hy : y ∈ obs U (.paid p))
    (le : length q x y ≤ q) (w : Fin d → K) :
    mask K d U i (cores K ι d (delta x y w)) = 0 := by
  by_cases eq : x = y
  · simp [delta,eq]
  funext a
  change (if knows U i a then 0 else delta x y w (core a)) = 0
  split
  · rfl
  · rename_i unk
    have ax : core a ≠ x := by
      rintro rfl
      exact no_paid_core hq sub unk hx hy eq le
    have ay : core a ≠ y := by
      rintro rfl
      have sym : length q (core a) x = length q x (core a) := by
        simp only [length, ite_eq_right ax, ite_eq_right eq]
        split_ifs <;> first | rfl | tauto
      exact no_paid_core hq sub unk hy hx ax (sym.trans_le le)
    simp [delta, Pi.single_eq_of_ne ax, Pi.single_eq_of_ne ay]

private theorem masked_target (U : ι → Set ι) (i : ι) (w : Fin d → K) :
    mask K d U i (cores K ι d (delta (core i) (probe i) w)) = Pi.single i w := by
  funext a
  change (if knows U i a then 0 else delta (core i) (probe i) w (core a)) =
    (Pi.single i w : ι → Fin d → K) a
  by_cases h : a = i
  · subst a
    simp [knows, delta]
  · have ne : core a ≠ core i := by simp [h]
    simp [delta, Pi.single_eq_of_ne h, Pi.single_eq_of_ne ne]

private theorem residual_covers (hq : 1 < q) (valid : ValidAt U q j s v)
    (cov : Covers U q j s v) (W : Submodule K (ι → Fin d → K))
    (free : ∀ l, owner U j l = none → cores K ι d (v l) ∈ W)
    (i : ι) (w : Fin d → K) :
    Pi.single i w ∈ W.map (mask K d U i) := by
  let P := (W.map (mask K d U i)).comap ((mask K d U i).comp (cores K ι d))
  have demand : delta (core i) (probe i) w ∈ P := by
    apply cov (.ask i) (core i) (by simp [obs, baseSet]) (probe i) (by simp [obs])
    intro l sub time
    cases he : owner U j l with
    | none => exact ⟨_, free l he, rfl⟩
    | some p =>
      have ar : arrow (core i) (probe i) := ⟨i, Or.inr rfl, Or.inl rfl⟩
      have b : s l ≤ q := by simpa [length, ar] using time
      have paid := owner_iff.mp he
      rw [paid] at sub
      apply valid l
      rw [paid]
      intro x hx y hy hxy z
      change mask K d U i (cores K ι d (delta x y z)) ∈ W.map _
      rw [mask_paid hq sub hx hy (hxy.trans b)]
      exact Submodule.zero_mem _
  change mask K d U i (cores K ι d (delta (core i) (probe i) w)) ∈ W.map _ at demand
  rwa [masked_target] at demand

private theorem lift_columns (W : Submodule K (ι → Fin d → K))
    (i : ι) (h : ∀ w : Fin d → K, Pi.single i w ∈ W.map (mask K d U i)) :
    ∃ C : (Fin d → K) →ₗ[K] W, ∀ w, mask K d U i (C w).val = Pi.single i w := by
  let F := (mask K d U i).comp W.subtype
  let G := LinearMap.single K (fun _ : ι => Fin d → K) i
  have hg (w : Fin d → K) : G w ∈ LinearMap.range F := by
    rw [show LinearMap.range F = W.map (mask K d U i) by
      unfold F
      rw [LinearMap.range_comp, Submodule.range_subtype]]
    exact h w
  obtain ⟨C, hc⟩ := Module.projective_lifting_property F.rangeRestrict
    (G.codRestrict _ hg) (LinearMap.range_eq_top.mp F.range_rangeRestrict)
  exact ⟨C, fun w => congrArg Subtype.val (LinearMap.congr_fun hc w)⟩

private theorem fit [Fintype ι] (hu : ∀ i, i ∉ U i)
    (W : Submodule K (ι → Fin d → K))
    (h : ∀ i, ∀ w : Fin d → K, Pi.single i w ∈ W.map (mask K d U i)) :
    BlockFit K U d (finrank K W) := by
  choose C hc using fun i => lift_columns W i (h i)
  let M := LinearMap.lsum K (fun _ : ι => Fin d → K) K C
  have col (i : ι) (w : Fin d → K) :
      (W.subtype.comp M) (Pi.single i w) = (C i w).val := by
    rw [LinearMap.comp_apply, show M (Pi.single i w) = C i w from
      LinearMap.lsum_piSingle K (fun _ : ι => Fin d → K) K C i w]
    rfl
  have de : (fun a b : ι => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ι) := Subsingleton.elim _ _
  refine ⟨W.subtype.comp M, ?_, ?_, ?_⟩
  · intro i w
    rw [de, col]
    have a := congrFun (hc i w) i
    simpa [mask, knows] using a
  · intro i j hji w
    rw [de, col]
    have ne : i ≠ j := by rintro rfl; exact hu i hji
    have a := congrFun (hc j w) i
    simpa [mask, knows, hji, Pi.single_eq_of_ne ne] using a
  · have le := LinearMap.range_comp_le_range M W.subtype
    rw [Submodule.range_subtype] at le
    exact Submodule.finrank_mono le

/-- The two-point queries consume at least d relations each. All other
relations project onto a single space containing a fitting matrix's image. -/
theorem lower {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → Set ι)
    (hu : ∀ i, i ∉ U i) {q : ℝ} (hq : 1 < q) (K : Type) [Field K] (d r : ℕ)
    (h : Test (obs U) (length q) q K d r) :
    ∃ s, Fintype.card (Pair ι) * d + s ≤ r ∧ BlockFit K U d s := by
  obtain ⟨L, fin, j, t, v, cost, _, valid, cov⟩ := h
  let B := {l // owner U j l = none}
  let a : B → ι → Fin d → K := fun l => cores K ι d (v l.val)
  let W := Submodule.span K (Set.range a)
  have free (l : L) (hl : owner U j l = none) : cores K ι d (v l) ∈ W :=
    Submodule.subset_span (show cores K ι d (v l) ∈ Set.range a from ⟨⟨l, hl⟩, rfl⟩)
  refine ⟨finrank K W, ?_, fit hu W (residual_covers hq valid cov W free)⟩
  have split := Fintype.card_congr (Equiv.sigmaFiberEquiv (owner U j))
  rw [Fintype.card_sigma, Fintype.sum_option] at split
  have many : Fintype.card (Pair ι) * d ≤
      ∑ p : Pair ι, Fintype.card {l // owner U j l = some p} := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun p _ => paid_cost valid cov p)
  rw [Nat.add_comm]
  exact (Nat.add_le_add (show finrank K W ≤ Fintype.card B from finrank_range_le_card a)
    many).trans (split.le.trans cost)

end ComponentCosts.Gadget
