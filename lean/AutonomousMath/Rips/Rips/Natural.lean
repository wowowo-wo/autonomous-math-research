import Rips.Last
import Rips.Filtration

namespace Rips
open Classical Finset
variable {X : Type} {m : ℕ} {π : Fin m → X → X} {r : Fin m → ℝ}
  (hlate : ∀ i j, i ≤ j → ∀ x, π j (π i x) = π j x)

include hlate in
theorem proj_later (s t : ℝ) (hst : s ≤ t) (x : X) :
    proj π r t (proj π r s x) = proj π r t x := by
  cases hs : last r s with
  | none => rw [proj_none π r s hs]; rfl
  | some i =>
    have hi := ((last_some r s i).mp hs).1.trans hst
    cases ht : last r t with
    | none => exact False.elim (((last_none r t).mp ht i).not_ge hi)
    | some j =>
      rw [proj_some π r s i hs,proj_some π r t j ht]
      exact hlate i j (((last_some r t j).mp ht).2 i hi) x

variable [Fintype X] [MetricSpace X]
  (pos : ∀ i, 0 < r i) (strict : StrictMono r)

theorem level_F (t : ℝ) : level π r t ⊆ F π r t := by
  cases h : last r t with
  | none =>
    rw [level_none π r t h]
    exact subset_union_left
  | some i =>
    rw [level_some π r t i h]
    intro σ hσ
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,((last_some r t i).mp h).1⟩,mem_union_left _ hσ⟩)

include hlate pos strict in
theorem F_level (t : ℝ) (σ : Finset X) (hσ : σ ∈ F π r t) :
    σ.image (proj π r t) ∈ level π r t := by
  cases h : last r t with
  | none =>
    rw [level_none π r t h,proj_none π r t h,image_id]
    rcases mem_union.mp hσ with a|b
    · exact a
    obtain ⟨j,hj,_⟩ := mem_biUnion.mp b
    exact False.elim (((last_none r t).mp h j).not_ge (mem_filter.mp hj).2)
  | some i =>
    rw [level_some π r t i h,proj_some π r t i h]
    apply F_project hlate pos strict
    rcases mem_union.mp hσ with a|b
    · exact mem_union_left _ a
    obtain ⟨j,hj,hadd⟩ := mem_biUnion.mp b
    have le := ((last_some r t i).mp h).2 j (mem_filter.mp hj).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr
      ⟨mem_univ _,strict.monotone le⟩,hadd⟩)

include hlate pos strict in
theorem level_map (s t : ℝ) (hst : s ≤ t) (σ : Finset X) (hσ : σ ∈ level π r s) :
    σ.image (proj π r t) ∈ level π r t :=
  F_level hlate pos strict t σ (F_mono hst (level_F s hσ))

include hlate in
theorem level_fix (t : ℝ) (σ : Finset X) (hσ : σ ∈ level π r t) (x : X) (hx : x ∈ σ) :
    proj π r t x = x := by
  cases h : last r t with
  | none => rw [proj_none π r t h]; rfl
  | some i =>
    rw [level_some π r t i h] at hσ
    obtain ⟨y,hy⟩ := (mem_active.mp hσ).2
    obtain ⟨z,_,rfl⟩ := mem_image.mp (hy hx)
    rw [proj_some π r t i h,hlate i i le_rfl]

theorem level_nonempty (t : ℝ) (σ : Finset X) (hσ : σ ∈ level π r t) : σ.Nonempty := by
  cases h : last r t with
  | none =>
    rw [level_none π r t h] at hσ
    obtain ⟨x,_,rfl⟩ := mem_image.mp hσ
    exact singleton_nonempty _
  | some i =>
    rw [level_some π r t i h] at hσ
    exact (mem_active.mp hσ).1

include hlate pos strict in
theorem Hull_mono (s t : ℝ) (hst : s ≤ t) : Hull π r s ⊆ Hull π r t := by
  intro σ hσ
  obtain ⟨ne,a⟩ := (mem_Hull π r s σ).mp hσ
  have h := level_map hlate pos strict s t hst _ a
  rw [image_image,show proj π r t ∘ proj π r s = proj π r t from
    funext (proj_later hlate s t hst)] at h
  exact (mem_Hull π r t σ).mpr ⟨ne,h⟩

include hlate in
theorem level_Hull (t : ℝ) : level π r t ⊆ Hull π r t := by
  intro σ hσ
  refine (mem_Hull π r t σ).mpr ⟨level_nonempty t σ hσ,?_⟩
  rw [image_congr (g := id) (level_fix hlate t σ hσ),image_id]
  exact hσ

include hlate in
theorem Hull_contiguous (t : ℝ) (σ : Finset X) (hσ : σ ∈ Hull π r t) :
    σ ∪ σ.image (proj π r t) ∈ Hull π r t := by
  obtain ⟨ne,a⟩ := (mem_Hull π r t σ).mp hσ
  refine (mem_Hull π r t _).mpr ⟨ne.mono subset_union_left,?_⟩
  rw [image_union,image_image,show proj π r t ∘ proj π r t = proj π r t from
    funext (proj_later hlate t t le_rfl),union_idempotent]
  exact a

end Rips
