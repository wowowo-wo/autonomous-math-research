import ComponentCosts.EdgeRank
import ComponentCosts.Variation

/-! Exact finite grades when one shift already closes the observed
distance levels. The grade records the observed subset and a set of
edges. Inclusion orders both coordinates. -/

namespace ComponentCosts.ExactCost

open Gadget
open scoped Classical

namespace ClosedLevels

variable {X : Type} [MetricSpace X] {q : ℝ}

private def levels (q s : ℝ) : Set (X × X) :=
  {e | ∃ x y : X, dist x y ≤ s ∧ dist e.1 e.2 ≤ q * dist x y}

private theorem at_level (hq : 1 ≤ q) {x y : X} {s : ℝ} (h : dist x y ≤ s) :
    (x,y) ∈ levels q s :=
  ⟨x, y, h, le_mul_of_one_le_left dist_nonneg hq⟩

/-- If an edge is already present, all relations active by its deadline
are assigned to this level or a smaller one. -/
private theorem active_levels
    (closed : ∀ x y u v w z : X, dist u v ≤ q * dist x y →
      dist w z ≤ q * dist u v → dist w z ≤ q * dist x y)
    {s : ℝ} {e : X × X} {L : Set (X × X)}
    (hl : L ∈ Set.range (levels q)) (he : e ∈ L) (hs : s ≤ q * dist e.1 e.2) :
    levels q s ⊆ L := by
  obtain ⟨t,rfl⟩ := hl
  obtain ⟨x,y,hxy,he⟩ := he
  rintro f ⟨u,v,hu,hf⟩
  exact ⟨x,y,hxy,closed x y u v f.1 f.2
    (closed x y e.1 e.2 u v he (hu.trans hs)) hf⟩

variable [Fintype X]

/-- The latest actual edge time, with zero included for the empty level. -/
private noncomputable def birth (L : Set (X × X)) : ℝ :=
  (insert 0 (L.toFinset.image (fun e => dist e.1 e.2))).max'
    (Finset.insert_nonempty _ _)

private theorem birth_nonneg (L : Set (X × X)) : 0 ≤ birth L :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem by_birth {L : Set (X × X)} {e : X × X} (he : e ∈ L) :
    dist e.1 e.2 ≤ birth L := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, Set.mem_toFinset.mpr he, rfl⟩)

private theorem birth_le (hq : 1 ≤ q) {x y : X} {L : Set (X × X)}
    (hl : L ⊆ levels q (dist x y)) : birth L ≤ q * dist x y := by
  have hq0 := zero_le_one.trans hq
  apply Finset.max'_le
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact mul_nonneg hq0 dist_nonneg
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨u,v,hu,h⟩ := hl (Set.mem_toFinset.mp he)
  exact h.trans (mul_le_mul_of_nonneg_left hu hq0)

end ClosedLevels

open ClosedLevels

theorem closed_levels {X I : Type} [MetricSpace X] [DecidableEq X] [Fintype X] [Fintype I]
    (R : I → Set X) {q : ℝ} (hq : 1 ≤ q)
    (closed : ∀ x y u v w z : X, dist u v ≤ q * dist x y →
      dist w z ≤ q * dist u v → dist w z ≤ q * dist x y) :
    ∃ (G : Type) (_ : PartialOrder G) (_ : Fintype G) (S : G → Set (X × X)),
      Monotone S ∧ ∀ (K : Type) [Field K] (d r : ℕ),
        Test R dist q K d r ↔ Feasible (fun g => space K d (S g)) r := by
  let G := ↥(Set.range R) × ↥(Set.range (levels (X := X) q))
  let : Fintype G := Fintype.ofFinite G
  let grade (i : I) (s : ℝ) : G := (Set.rangeFactorization R i,
    Set.rangeFactorization (levels (X := X) q) s)
  let S (g : G) : Set (X × X) :=
    {e | e.1 ∈ g.1.val ∧ e.2 ∈ g.1.val ∧ e ∈ g.2.val}
  let index (g : G) : I := g.1.property.choose
  have obs_eq (g : G) : R (index g) = g.1.val := g.1.property.choose_spec
  refine ⟨G, inferInstance, inferInstance, S, ?_, ?_⟩
  · intro g h hgh e he
    have sub : g.1.val ⊆ h.1.val := hgh.1
    exact ⟨sub he.1, sub he.2.1, hgh.2 he.2.2⟩
  intro K _ d r
  constructor
  · rintro ⟨L, fin, j, s, v, cost, _, valid, cover⟩
    let pos (l : L) := grade (j l) (s l)
    let fiber (g : G) := Finset.univ.filter fun l => pos l = g
    let A (g : G) := (fiber g).image v
    refine ⟨A, ?_, ?_, ?_⟩
    · have total : (∑ g, (fiber g).card) = Fintype.card L := by
        simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter
          (Finset.univ : Finset L) Finset.univ pos
      exact (Finset.sum_le_sum fun g _ => (Finset.card_image_le :
        (A g).card ≤ (fiber g).card)).trans (total.le.trans cost)
    · intro g z hz
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
      obtain rfl : pos l = g := (Finset.mem_filter.mp hl).2
      apply valid
      intro x hx y hy hxy w
      exact (space_le_iff K d (S (pos l)) _).mp le_rfl (x,y)
        ⟨hx, hy, at_level hq hxy⟩ w
    · intro g
      apply (space_le_iff K d (S g) _).mpr
      rintro ⟨x,y⟩ ⟨hx, hy, hxy⟩ w
      apply cover (index g) x (by rw [obs_eq]; exact hx) y (by rw [obs_eq]; exact hy) w
      intro l sub bound
      have hpos : pos l ≤ g := by
        rw [obs_eq] at sub
        exact ⟨sub, active_levels closed g.2.property hxy bound⟩
      have hm : v l ∈ A (pos l) := Finset.mem_image.mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩, rfl⟩
      exact (le_iSup₂_of_le (pos l) hpos le_rfl :
        Submodule.span K (A (pos l) : Set (X → Fin d → K)) ≤
        ⨆ h, ⨆ (_ : h ≤ g), Submodule.span K (A h : Set (X → Fin d → K)))
          (Submodule.subset_span hm)
  · rintro ⟨A, cost, valid, cover⟩
    let L := (g : G) × ↥(A g)
    let j (l : L) := index l.1
    let s (l : L) := birth l.1.2.val
    let v (l : L) := l.2.val
    refine ⟨L, inferInstance, j, s, v, ?_, ?_, ?_, ?_⟩
    · simpa only [L, Fintype.card_sigma, Fintype.card_coe] using cost
    · exact fun l => birth_nonneg _
    · intro l P h
      have le : space K d (S l.1) ≤ P := by
        apply (space_le_iff K d (S l.1) P).mpr
        rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩ w
        exact h x (by rw [show R (j l) = _ from obs_eq l.1]; exact hx)
          y (by rw [show R (j l) = _ from obs_eq l.1]; exact hy) (by_birth hxy) w
      exact le (valid l.1 _ l.2.property)
    · intro i x hx y hy w P h
      let g := grade i (dist x y)
      have mem : delta x y w ∈ space K d (S g) :=
        (space_le_iff K d (S g) _).mp le_rfl (x,y)
          ⟨hx,hy,at_level hq le_rfl⟩ w
      suffices le : space K d (S g) ≤ P from le mem
      refine (cover g).trans (iSup_le fun f => iSup_le fun hf => ?_)
      apply Submodule.span_le.mpr
      intro z hz
      apply h ⟨f,⟨z,hz⟩⟩ _ (birth_le hq hf.2)
      change R (index f) ⊆ R i
      rw [obs_eq]
      exact hf.1

end ComponentCosts.ExactCost
