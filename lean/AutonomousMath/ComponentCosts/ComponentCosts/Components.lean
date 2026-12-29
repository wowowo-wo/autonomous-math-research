import ComponentCosts.Presentation
import ComponentCosts.Quotients

/-! The budget for a filtration of components is over all finite
presentations and all interleavings of their actual quotient spaces. -/

namespace ComponentCosts.Observations

open scoped Classical

variable {X I : Type} {c : ℝ}
section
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

end

variable (R : I → Set X) [MetricSpace X] {m b : ℕ} (loc : Fin m ≃ X × Fin b)
  (K : Type) [Field K] (d : ℕ)

/-- Each vertex has b layers of d-dimensional coefficients. At each grade
the fiber is the free space on the active labels modulo all edge differences
in that range at that threshold, separately for each layer. -/
def components : Levels I K (Fin m → Fin d → K) :=
  ⟨fun i _ => labels R loc K d i, kernelAt R loc K d⟩

theorem component_budget (p : X → I) (hp : ∀ x, R (p x) = {x})
    (hc : 1 ≤ c) (r : ℕ) :
    QuotientBudget R (components R loc K d) hc r ↔ Timed R loc K d (c*c) r := by
  obtain ⟨v,hv⟩ := labels_basis R loc K d p hp
  let e : Frame R (components R loc K d) (Fin m × Fin d) :=
    ⟨v,fun a => p (loc a.1).1,fun _ => 0,fun _ => le_rfl,hv⟩
  have hf : Filtration R (components R loc K d) :=
    ⟨frame_mono R e,fun _ _ _ _ _ hi ht => kernel_mono R loc K d hi ht⟩
  rw [quotient_budget_iff R _ hf]
  exact presentation_iff e (fun _ => rfl) (kernel_zero R loc K d)
    (fun i t _ => kernel_labels R loc K d i t) hf.relations (lt_of_lt_of_le zero_lt_one hc)

variable [Fintype I]

/-- A single directed instance tests the interleaving budget over every
field at every positive block length. The two possible optima differ
by one broadcast symbol. -/
theorem component_normal_form (p : X → I) (hp : ∀ x, R (p x) = {x})
    (hR : ∀ i, (R i).Nonempty) (hb : 0 < b) (hc : 1 ≤ c) (a : ℕ) :
    ∃ (G : Type) (_ : Finite G) (U : G → Set G), (∀ i, i ∉ U i) ∧
      ∀ (k : Type) [Field k], fractional k U = 3 ∧
      ∀ (n r : ℕ), 0 < n →
        (LinearBroadcast k U n r ↔ 3*n < r ∨
          (3*n = r ∧ QuotientBudget R (components R loc k n) hc (a*n))) := by
  obtain ⟨G,hG,U,hU,h⟩ := metric_normal_form R loc (c*c) a
  refine ⟨G,hG,U,hU,?_⟩
  intro k _
  refine ⟨(h k).1,?_⟩
  intro n r hn
  rw [component_budget R loc k n p hp hc,timed_iff R loc k n hR hb (mul_self_nonneg c)]
  exact (h k).2 n r hn

end ComponentCosts.Observations
