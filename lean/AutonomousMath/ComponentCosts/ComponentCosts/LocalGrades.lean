import ComponentCosts.Costs

/-! Exact costs via levels closed under the deadline rule inside each range. -/
namespace ComponentCosts.ExactCost

open Gadget
open scoped Classical

namespace LocalGrades

variable {X : Type} [MetricSpace X] {q : ℝ}

private def stable (q : ℝ) (B : Set X) (L : Set (X × X)) : Prop :=
  ∀ e ∈ L, ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ q * dist e.1 e.2 → (x,y) ∈ L

private def hull (q : ℝ) (B : Set X) (s : ℝ) : Set (X × X) :=
  {e | ∀ L, stable q B L →
    (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ s → (x,y) ∈ L) → e ∈ L}

private theorem hull_stable (q : ℝ) (B : Set X) (s : ℝ) : stable q B (hull q B s) := by
  intro e he x hx y hy d L st inc
  exact st e (he L st inc) x hx y hy d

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
    (hl : ∀ e ∈ L, dist e.1 e.2 ≤ q * dist x y) : birth L ≤ q * dist x y := by
  have hq0 := zero_le_one.trans hq
  apply Finset.max'_le
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact mul_nonneg hq0 dist_nonneg
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
  exact hl e (Set.mem_toFinset.mp he)

end LocalGrades

open LocalGrades

theorem local_levels {X I : Type} [MetricSpace X] [DecidableEq X] [Fintype X] [Fintype I]
    (R : I → Set X) {q : ℝ} (hq : 1 ≤ q)
    (closed : ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, ∃ j, R j ⊆ R i ∧ x ∈ R j ∧ y ∈ R j ∧
      ∀ u ∈ R j, ∀ v ∈ R j, ∀ w ∈ R j, ∀ z ∈ R j, dist u v ≤ q * dist x y →
      dist w z ≤ q * dist u v → dist w z ≤ q * dist x y) :
    ∃ (G : Type) (_ : PartialOrder G) (_ : Fintype G) (S : G → Set (X × X)),
      Monotone S ∧ ∀ (K : Type) [Field K] (d r : ℕ),
        Test R dist q K d r ↔ Feasible (fun g => space K d (S g)) r := by
  let G := {p : ↥(Set.range R) × Set (X × X) // stable q p.1.val p.2}
  let : Fintype G := Fintype.ofFinite G
  let grade (i : I) (s : ℝ) : G :=
    ⟨(Set.rangeFactorization R i, hull q (R i) s), hull_stable q (R i) s⟩
  let S (g : G) : Set (X × X) :=
    {e | e.1 ∈ g.val.1.val ∧ e.2 ∈ g.val.1.val ∧ e ∈ g.val.2}
  let index (g : G) : I := g.val.1.property.choose
  have obs_eq (g : G) : R (index g) = g.val.1.val := g.val.1.property.choose_spec
  refine ⟨G, inferInstance, inferInstance, S, ?_, ?_⟩
  · intro g h hgh e he
    have sub : g.val.1.val ⊆ h.val.1.val := hgh.1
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
        ⟨hx, hy, fun _ _ inc => inc x hx y hy hxy⟩ w
    · intro g
      apply (space_le_iff K d (S g) _).mpr
      rintro ⟨x,y⟩ ⟨hx, hy, hxy⟩ w
      apply cover (index g) x (by rw [obs_eq]; exact hx) y (by rw [obs_eq]; exact hy) w
      intro l sub bound
      have hpos : pos l ≤ g := by
        rw [obs_eq] at sub
        refine ⟨sub, ?_⟩
        intro e he
        change e ∈ hull q (R (j l)) (s l) at he
        apply he g.val.2
        · intro f hf u hu z hz hd
          exact g.property f hf u (sub hu) z (sub hz) hd
        · intro u hu z hz hd
          exact g.property (x,y) hxy u (sub hu) z (sub hz) (hd.trans bound)
      have hm : v l ∈ A (pos l) := Finset.mem_image.mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩, rfl⟩
      exact (le_iSup₂_of_le (pos l) hpos le_rfl :
        Submodule.span K (A (pos l) : Set (X → Fin d → K)) ≤
        ⨆ h, ⨆ (_ : h ≤ g), Submodule.span K (A h : Set (X → Fin d → K)))
          (Submodule.subset_span hm)
  · rintro ⟨A, cost, valid, cover⟩
    let L := (g : G) × ↥(A g)
    let j (l : L) := index l.1
    let s (l : L) := birth l.1.val.2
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
      obtain ⟨k,sub,xk,yk,hk⟩ := closed i x hx y hy
      let E : Set (X × X) := {e | e.1 ∈ R k ∧ e.2 ∈ R k ∧ dist e.1 e.2 ≤ q * dist x y}
      have st : stable q (R k) E := by
        rintro ⟨u,v⟩ ⟨hu,hv,hd⟩ w hw z hz ht
        exact ⟨hw,hz,hk u hu v hv w hw z hz hd ht⟩
      let g : G := ⟨(Set.rangeFactorization R k,E),st⟩
      have mem : delta x y w ∈ space K d (S g) :=
        (space_le_iff K d (S g) _).mp le_rfl (x,y)
          ⟨xk,yk,xk,yk,le_mul_of_one_le_left dist_nonneg hq⟩ w
      suffices le : space K d (S g) ≤ P from le mem
      refine (cover g).trans (iSup_le fun f => iSup_le fun hf => ?_)
      apply Submodule.span_le.mpr
      intro z hz
      have bd : birth f.val.2 ≤ q * dist x y :=
        birth_le hq (fun e he => (show e ∈ E from hf.2 he).2.2)
      apply h ⟨f,⟨z,hz⟩⟩ _ bd
      change R (index f) ⊆ R i
      rw [obs_eq]
      exact Set.Subset.trans hf.1 sub

end ComponentCosts.ExactCost

namespace ComponentCosts.Observations

open ExactCost
open scoped Classical

def Input.localCondition (P : Input 1) (q : ℝ) : Prop :=
  letI := P.metric
  ∀ i, ∀ x ∈ P.R i, ∀ y ∈ P.R i, ∃ j, P.R j ⊆ P.R i ∧ x ∈ P.R j ∧ y ∈ P.R j ∧
    ∀ u ∈ P.R j, ∀ v ∈ P.R j, ∀ w ∈ P.R j, ∀ z ∈ P.R j, dist u v ≤ q * dist x y →
    dist w z ≤ q * dist u v → dist w z ≤ q * dist x y

theorem local_rigidity {μ : ℝ} (P : Input 1) (hμ : 1 ≤ μ)
    (h : P.localCondition (μ*μ)) : P.linearCost hμ := by
  let := P.metric
  let := P.fin
  let := Fintype.ofEquiv (Fin P.m) (P.loc.trans (Equiv.prodUnique P.X (Fin 1)))
  obtain ⟨G,order,fin,S,mono,law⟩ :=
    local_levels P.R (one_le_mul_of_one_le_of_one_le hμ hμ) h
  obtain ⟨n,hn⟩ := uniform_cost S mono
  refine ⟨n,?_⟩
  intro K _ d r
  exact (P.budget_iff_test hμ K d r).trans ((law K d r).trans (hn K d r))

end ComponentCosts.Observations
