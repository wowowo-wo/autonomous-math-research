import ComponentCosts.MetricBudget
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-! Discretizing the entire real filtration, including births between metric values. -/

namespace ComponentCosts.Observations

open Slots
open scoped Classical

variable {X I : Type} [MetricSpace X] [Fintype I] {m b : ℕ}
  (R : I → Set X) (loc : Fin m ≃ X × Fin b)
  (K : Type) [Field K] (d : ℕ)

/-- Edge relations at one grade, extended by zero. -/
def kernelAt (i : I) (t : ℝ) : Submodule K (Fin m → Fin d → K) :=
  edgeSpan K (Fin d → K) {e | inside R loc i e ∧ radius loc e ≤ t}

variable {Z L : Type} [AddCommGroup Z] [Module K Z]

/-- One vector per relation. Equal range sets give identical activation
conditions, even if they have different indices. -/
def generated (j : L → I) (s : L → ℝ) (v : L → Z) (i : I) (t : ℝ) : Submodule K Z :=
  ⨆ l, ⨆ (_ : R (j l) ⊆ R i ∧ s l ≤ t), Submodule.span K ({v l} : Set Z)

omit [MetricSpace X] [Fintype I] in
theorem generator_mem (j : L → I) (s : L → ℝ) (v : L → Z) (l : L)
    (i : I) (t : ℝ) (h : R (j l) ⊆ R i ∧ s l ≤ t) :
    v l ∈ generated R K j s v i t :=
  (le_iSup₂_of_le l h le_rfl :
    Submodule.span K ({v l} : Set Z) ≤ generated R K j s v i t)
    (Submodule.subset_span (Set.mem_singleton _))

omit [MetricSpace X] [Fintype I] in
theorem generated_le (j : L → I) (s : L → ℝ) (v : L → Z)
    (i : I) (t : ℝ) (P : Submodule K Z)
    (h : ∀ l, R (j l) ⊆ R i ∧ s l ≤ t → v l ∈ P) :
    generated R K j s v i t ≤ P :=
  iSup_le fun l => iSup_le fun hl => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (h l hl))

omit [Fintype I] in
theorem kernel_mono {i i' : I} {t t' : ℝ} (hi : R i ⊆ R i') (ht : t ≤ t') :
    kernelAt R loc K d i t ≤ kernelAt R loc K d i' t' := by
  unfold kernelAt edgeSpan
  refine iSup_le fun e => iSup_le fun he => ?_
  have he' : inside R loc i' e ∧ radius loc e ≤ t' :=
    ⟨⟨hi he.1.1, hi he.1.2.1, he.1.2.2⟩, he.2.trans ht⟩
  exact le_iSup₂_of_le e he' le_rfl

/-- Both inclusions hold at every nonnegative time in every range. -/
def Timed (q : ℝ) (r : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (j : L → I) (s : L → ℝ) (v : L → Fin m → Fin d → K),
    Fintype.card L ≤ r ∧ (∀ l, 0 ≤ s l) ∧
    ∀ i t, 0 ≤ t →
      generated R K j s v i t ≤ kernelAt R loc K d i t ∧
      kernelAt R loc K d i t ≤ generated R K j s v i (q*t)

theorem of_normalized {q : ℝ} {r : ℕ} (hq : 0 ≤ q)
    (h : Normalized R loc q K d r) : Timed R loc K d q r := by
  obtain ⟨A, cost, valid, cover⟩ := h
  let L := (g : Grade R loc) × ↥(A g)
  let j : L → I := fun l => l.1.val.1
  let s : L → ℝ := fun l => radius loc l.1.val.2
  let v : L → Fin m → Fin d → K := fun l => l.2.val
  refine ⟨L, inferInstance, j, s, v, ?_, fun _ => dist_nonneg, ?_⟩
  · simpa only [L, Fintype.card_sigma, Fintype.card_coe] using cost
  intro i t _
  constructor
  · apply generated_le
    intro l hl
    exact (kernel_mono R loc K d hl.1 hl.2) (valid l.1 _ l.2.property)
  · unfold kernelAt edgeSpan
    refine iSup_le fun e => iSup_le fun he => ?_
    let g : Grade R loc := ⟨(i,e),he.1⟩
    refine (cover g).trans (iSup_le fun f => iSup_le fun hf => ?_)
    have hf' := (Finset.mem_filter.mp hf).2
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact generator_mem R K j s v ⟨f,⟨x,hx⟩⟩ i (q*t)
      ⟨hf'.1, hf'.2.trans (mul_le_mul_of_nonneg_left he.2 hq)⟩

omit [Fintype I] in
theorem round_down (hR : ∀ i, (R i).Nonempty) (hb : 0 < b)
    (i : I) (t : ℝ) (ht : 0 ≤ t) :
    ∃ g : Grade R loc, g.val.1 = i ∧ radius loc g.val.2 ≤ t ∧
      kernelAt R loc K d i t ≤ edgeSpan K (Fin d → K) (edges R loc g) := by
  let S := Finset.univ.filter fun e => inside R loc i e ∧ radius loc e ≤ t
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := hR i
    let u := loc.symm (x, ⟨0,hb⟩)
    refine ⟨(u,u),Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simp [inside,u,hx]
    · simpa [radius] using ht
  obtain ⟨e,he,hm⟩ := S.exists_max_image (radius loc) hS
  obtain ⟨_,hi,ht'⟩ := Finset.mem_filter.mp he
  refine ⟨⟨(i,e),hi⟩, rfl, ht', ?_⟩
  unfold kernelAt edgeSpan
  refine iSup_le fun f => iSup_le fun hf => ?_
  have hf' : f ∈ edges R loc ⟨(i,e),hi⟩ :=
    ⟨hf.1, hm f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)⟩
  exact le_iSup₂_of_le f hf' le_rfl

theorem to_normalized (hR : ∀ i, (R i).Nonempty) (hb : 0 < b)
    {q : ℝ} {r : ℕ} (h : Timed R loc K d q r) : Normalized R loc q K d r := by
  obtain ⟨L,fin,j,s,v,cost,hs,bounds⟩ := h
  choose g hj hg hker using fun l => round_down R loc K d hR hb (j l) (s l) (hs l)
  let fiber : Grade R loc → Finset L := fun a => Finset.univ.filter fun l => g l = a
  let A := fun a => (fiber a).image v
  refine ⟨A, ?_, ?_, ?_⟩
  · have sum : (∑ a, (fiber a).card) = Fintype.card L := by
      simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset L) Finset.univ g
    exact (Finset.sum_le_sum fun a _ => (Finset.card_image_le :
      (A a).card ≤ (fiber a).card)).trans (sum.le.trans cost)
  · intro a x hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    obtain rfl : g l = a := (Finset.mem_filter.mp hl).2
    apply hker l
    apply (bounds _ _ (hs l)).1
    exact generator_mem R K j s v l (j l) (s l) ⟨Set.Subset.rfl,le_rfl⟩
  · intro a
    let i := a.val.1
    let t := radius loc a.val.2
    have inc : LinearMap.range (difference K (Fin d → K) a.val.2.1 a.val.2.2) ≤
        kernelAt R loc K d i t := by
      unfold kernelAt edgeSpan
      exact le_iSup₂_of_le a.val.2 ⟨a.property, le_rfl⟩ le_rfl
    refine inc.trans (((bounds i t dist_nonneg).2).trans ?_)
    apply generated_le
    intro l hl
    have ha : g l ∈ active R loc q a := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, (hg l).trans hl.2⟩
      rw [hj]
      exact hl.1
    have hm : v l ∈ A (g l) :=
      Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,rfl⟩
    exact (le_iSup₂_of_le (g l) ha le_rfl :
      Submodule.span K (A (g l) : Set (Fin m → Fin d → K)) ≤
      ⨆ f ∈ active R loc q a, Submodule.span K (A f : Set (Fin m → Fin d → K)))
       (Submodule.subset_span hm)

theorem timed_iff (hR : ∀ i, (R i).Nonempty) (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q)
    (r : ℕ) : Timed R loc K d q r ↔ Normalized R loc q K d r :=
  ⟨to_normalized R loc K d hR hb,of_normalized R loc K d hq⟩

end ComponentCosts.Observations
