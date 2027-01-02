import Bic.Basic

/-! # From single-path extension to a reversible consistent conical bicombing -/

noncomputable section
open Set
namespace Bic

variable {X : Type*} [MetricSpace X]

/-- The choice specifies values only on the unit interval.  Consistency allows
both orientations of each subsegment. -/
structure ExtendsBicombing (C : Set (ℝ → X)) (σ : X → X → ℝ → X) : Prop where
  geodesic : ∀ x y, Geo x y (σ x y)
  reversible : ∀ x y, ∀ t ∈ I, σ y x t = σ x y (1 - t)
  consistent : ∀ x y, ∀ a ∈ I, ∀ b ∈ I, ∀ t ∈ I,
    σ (σ x y a) (σ x y b) t = σ x y (mix a b t)
  conical : ∀ x y u v, ∀ t ∈ I,
    dist (σ x y t) (σ u v t) ≤ mix (dist x u) (dist y v) t
  joint : ∀ x y u v, Joint (σ x y) (σ u v)
  prescribed : ∀ p ∈ C, ∀ t ∈ I, σ (p 0) (p 1) t = p t

theorem joint_symm {p q : ℝ → X} (h : Joint p q) : Joint q p := by
  intro a ha b hb u hu v hv t ht
  rw [dist_comm (q _), dist_comm (q a), dist_comm (q b)]
  exact h u hu v hv a ha b hb t ht

private theorem joint_self_of_geo {p : ℝ → X} {x y : X} (h : Geo x y p) : Joint p p := by
  intro a ha b hb u hu v hv t ht
  rw [h.2.2 _ (mix_mem ha hb ht) _ (mix_mem hu hv ht),
    h.2.2 a ha u hu, h.2.2 b hb v hv]
  have he : mix a b t - mix u v t = (1 - t) * (a - u) + t * (b - v) := by
    unfold mix
    ring
  rw [he]
  have h₁ := abs_add_le ((1 - t) * (a - u)) (t * (b - v))
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at h₁
  exact (mul_le_mul_of_nonneg_right h₁ dist_nonneg).trans_eq (by unfold mix; ring)

/-- A compatible subarc and a path with the same endpoints agree on I. -/
private theorem joint_arc {p q : ℝ → X} (h : Joint p q) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (h₀ : q 0 = p a) (h₁ : q 1 = p b) {t : ℝ}
    (ht : t ∈ I) : q t = p (mix a b t) := by
  have hi := h a ha b hb 0 zeroI 1 oneI t ht
  have hm : mix 0 1 t = t := by simp [mix]
  rw [hm, h₀, h₁, dist_self, dist_self, mix_same] at hi
  exact (dist_eq_zero.mp (le_antisymm hi dist_nonneg)).symm

/-- A nonempty increasing chain of compatible families has compatible union. -/
theorem compatible_sUnion {S : Set (Set (ℝ → X))}
    (h : ∀ B ∈ S, Compatible B) (hc : IsChain (· ⊆ ·) S) (hn : S.Nonempty) :
    Compatible (⋃₀ S) := by
  obtain ⟨A,hA⟩ := hn
  refine ⟨fun x => mem_sUnion_of_mem ((h A hA).1 x) hA, ?_⟩
  rintro p ⟨B, hB, hp⟩ q ⟨D, hD, hq⟩
  rcases hc.total hB hD with hsub | hsub
  · exact (h D hD).2 p (hsub hp) q hq
  · exact (h B hB).2 p hp q (hsub hq)

private theorem maximal_compatible {C : Set (ℝ → X)} (hC : Compatible C) :
    ∃ M : Set (ℝ → X), C ⊆ M ∧ Maximal Compatible M := by
  apply zorn_subset_nonempty {M : Set (ℝ → X) | Compatible M} _ C hC
  intro S hS hc hn
  exact ⟨⋃₀ S, compatible_sUnion (fun _ h => hS h) hc hn, fun _ h => subset_sUnion_of_mem h⟩

private theorem path_of_maximal {M : Set (ℝ → X)} (hm : Maximal Compatible M)
    (hs : Step M) (x y : X) : ∃ p ∈ M, Geo x y p := by
  obtain ⟨p, hp, hj⟩ := hs x y
  have hi : Compatible (insert p M) := by
    refine ⟨fun z => mem_insert_of_mem _ (hm.prop.1 z), ?_⟩
    rintro q (rfl | hq) r (rfl | hr)
    · exact joint_self_of_geo hp
    · exact hj r hr
    · exact joint_symm (hj q hq)
    · exact hm.prop.2 q hq r hr
  exact ⟨p, hm.2 hi (subset_insert _ _) (mem_insert _ _), hp⟩

theorem ExtendsBicombing.restrict {C M : Set (ℝ → X)} {σ : X → X → ℝ → X}
    (hσ : ExtendsBicombing M σ) (hc : C ⊆ M) : ExtendsBicombing C σ :=
  { hσ with prescribed := fun p hp => hσ.prescribed p (hc hp) }

/-- Choose a geodesic for each ordered pair in a compatible family.
Every original path agrees with the choice on the unit interval. -/
theorem extend_of_paths {M : Set (ℝ → X)} (hm : Compatible M)
    (he : ∀ x y, ∃ p ∈ M, Geo x y p) :
    ∃ σ : X → X → ℝ → X, ExtendsBicombing M σ ∧ ∀ x y, σ x y ∈ M := by
  let σ : X → X → ℝ → X := fun x y => Classical.choose (he x y)
  have hσ : ∀ x y, σ x y ∈ M ∧ Geo x y (σ x y) :=
    fun x y => Classical.choose_spec (he x y)
  have hg : ∀ x y, Geo x y (σ x y) := fun x y => (hσ x y).2
  have hj : ∀ x y u v, Joint (σ x y) (σ u v) :=
    fun x y u v => hm.2 _ (hσ x y).1 _ (hσ u v).1
  refine ⟨σ, ⟨hg, ?_, ?_, ?_, hj, ?_⟩, fun x y => (hσ x y).1⟩
  · intro x y t ht
    have ha := joint_arc (hj x y y x) oneI zeroI
      ((hg y x).1.trans (hg x y).2.1.symm) ((hg y x).2.1.trans (hg x y).1.symm) ht
    simpa [mix] using ha
  · intro x y a ha b hb t ht
    exact joint_arc (hj x y _ _) ha hb (hg _ _).1 (hg _ _).2.1 ht
  · intro x y u v t ht
    have h := hj x y u v 0 zeroI 1 oneI 0 zeroI 1 oneI t ht
    have ht' : mix 0 1 t = t := by simp [mix]
    rwa [ht', (hg x y).1, (hg x y).2.1, (hg u v).1, (hg u v).2.1] at h
  · intro p hp t ht
    have h := joint_arc (hm.2 p hp _ (hσ (p 0) (p 1)).1) zeroI oneI
      (hg _ _).1 (hg _ _).2.1 ht
    simpa [mix] using h

/-- Single-path extension suffices to extend any prescribed compatible family. -/
theorem extend_of_step
    (hs : ∀ C : Set (ℝ → X), Compatible C → Step C)
    {C : Set (ℝ → X)} (hC : Compatible C) :
    ∃ σ : X → X → ℝ → X, ExtendsBicombing C σ := by
  obtain ⟨M, hCM, hm⟩ := maximal_compatible hC
  have he := path_of_maximal hm (hs M hm.prop)
  obtain ⟨σ,hσ,_⟩ := extend_of_paths hm.prop he
  exact ⟨σ,hσ.restrict hCM⟩

end Bic
