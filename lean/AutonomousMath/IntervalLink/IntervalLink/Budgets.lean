import IntervalLink.Presentation
import IntervalLink.Quotients

/- Adapted from the ComponentCosts package of preprint 020 by Ryo Fukano. -/

/-! The budget for a filtration of components is over all finite
presentations and all interleavings of their actual quotient spaces. -/

namespace IntervalLink.Linear

open scoped Classical

variable {X I : Type} {c : ℝ}
variable (R : I → Set X) {K Y : Type} [Field K]
  [AddCommGroup Y] [Module K Y]

/-- Auxiliary generators and relations may have arbitrary nonnegative
real birth times. Only relations count against the budget. -/
def QuotientBudget (A : Levels I K Y) (hc : 1 ≤ c) (r : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (J : Type) (_ : Fintype J)
    (B : Levels I K V) (_ : Frame R B J)
    (D : Type) (_ : Fintype D) (j : D → I) (s : D → ℝ) (v : D → V),
    Fintype.card D ≤ r ∧ (∀ l, 0 ≤ s l) ∧
    (∀ i t, 0 ≤ t → B.rel i t = generated R K j s v i t) ∧
    (∀ i t, 0 ≤ t → B.rel i t ≤ B.act i t) ∧
    ∃ (ha : Filtration R A) (hb : Filtration R B), QuotientInterleaved ha hb hc

theorem frame_mono {J : Type} {A : Levels I K Y} (e : Frame R A J)
    (i j : I) (s t : ℝ) (hs : 0 ≤ s) (h : R i ⊆ R j) (ht : s ≤ t) :
    A.act i s ≤ A.act j t := by
  rw [← e.active _ _ hs, ← e.active _ _ (hs.trans ht)]
  exact generated_mono R _ _ _ h ht

theorem quotient_budget_iff (A : Levels I K Y) (ha : Filtration R A)
    (hc : 1 ≤ c) (r : ℕ) :
    QuotientBudget R A hc r ↔ Presented R A c r := by
  constructor
  · rintro ⟨V,a,b,J,finJ,B,e,D,finD,j,s,v,h,hs,hv,hsub,hA,hB,hq⟩
    exact ⟨V,a,b,J,finJ,B,e,D,finD,j,s,v,h,hs,hv,hsub,
      (interleaved_iff_quotient hA hB hc).mpr hq⟩
  · rintro ⟨V,a,b,J,finJ,B,e,D,finD,j,s,v,h,hs,hv,hsub,hi⟩
    have hb : Filtration R B := by
      refine ⟨frame_mono R e,?_⟩
      intro i i' t t' ht hr ht'
      rw [hv _ _ ht,hv _ _ (ht.trans ht')]
      exact generated_mono R _ _ _ hr ht'
    exact ⟨V,a,b,J,finJ,B,e,D,finD,j,s,v,h,hs,hv,hsub,ha,hb,
      (interleaved_iff_quotient ha hb hc).mp hi⟩


end IntervalLink.Linear
