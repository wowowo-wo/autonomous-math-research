import Bic.Families

/-! # A minimal good family by intersection of chains -/
noncomputable section
open Set
namespace Bic

variable {X : Type*} [MetricSpace X] {C : Set (ℝ → X)}

/-- At each parameter take all balls containing at least one fiber of the chain. -/
private def chainCaps (D : Set (ℝ → Set X)) (t : ℝ) : Set (X × ℝ) :=
  {b | ∃ A ∈ D, Caps (A t) b.1 b.2}

private theorem lower_good (h : Hyper X) {x y : X} (D : Set (ℝ → Set X))
    (hg : ∀ A ∈ D, Good C x y A) (hc : IsChain (fun A B => B ≤ A) D)
    (A₀ : ℝ → Set X) (h₀ : A₀ ∈ D) :
    ∃ F : ℝ → Set X, Good C x y F ∧ ∀ A ∈ D, F ≤ A := by
  let F : ℝ → Set X := fun t => {z | ∀ A ∈ D, z ∈ A t}
  have hle : ∀ A ∈ D, F ≤ A := fun A hA _ _ hz => hz A hA
  have heq (t : ℝ) (ht : t ∈ I) : F t = {z | Holds (chainCaps D t) z} := by
    ext z
    constructor
    · rintro hz b ⟨A, hA, hb⟩
      exact hb z (hz A hA)
    · intro hz A hA
      exact (hg A hA).adm t ht z (fun c r hcr => hz (c,r) ⟨A, hA, hcr⟩)
  have hp (t : ℝ) (ht : t ∈ I) : PairwiseBalls (chainCaps D t) := by
    rintro b ⟨A,hA,hb⟩ c ⟨B,hB,hd⟩
    rcases hc.total hA hB with hsub | hsub
    · obtain ⟨z,hz⟩ := (hg B hB).ne t ht
      exact through (hb z (hsub t hz)) (hd z hz)
    · obtain ⟨z,hz⟩ := (hg A hA).ne t ht
      exact through (hb z hz) (hd z (hsub t hz))
  refine ⟨F, ?_, hle⟩
  constructor
  · intro t ht
    rw [heq t ht]
    exact h _ (hp t ht)
  · intro t ht
    rw [heq t ht]
    exact admissible_balls _
  · exact fun t ht z hz => (hg _ h₀).bd t ht z (hz A₀ h₀)
  · rintro p hp' a ha b hb u hu v hv r s ⟨z,hz,hzr⟩ ⟨w,hw,hws⟩ t ht
    have ht' := mix_mem ha hb ht
    have hn := mix_mono ht (dist_nonneg.trans hzr) (dist_nonneg.trans hws)
    rw [mix_same] at hn
    rw [heq _ ht']
    apply balls_hit h (hp _ ht') hn
    rintro c ⟨A,hA,hcap⟩
    obtain ⟨q,hq,hd⟩ := (hg A hA).near p hp' a ha b hb u hu v hv r s
      ⟨z,hz A hA,hzr⟩ ⟨w,hw A hA,hws⟩ t ht
    exact through hd (hcap q hq)

/-- A good family may be made minimal while staying inside it. -/
theorem minimal_good_le (h : Hyper X) {x y : X} {F : ℝ → Set X} (hF : Good C x y F) :
    ∃ A : ℝ → Set X, A ≤ F ∧ Good C x y A ∧ ∀ B, Good C x y B → B ≤ A → A ≤ B := by
  obtain ⟨A, hle, hm⟩ := zorn_ge_nonempty₀ {B | Good C x y B}
    (fun D hD hc => lower_good h D (fun _ hB => hD hB) hc) F hF
  exact ⟨A, hle, hm.prop, fun _ hB hBA => hm.2 hB hBA⟩

theorem minimal_good (h : Hyper X) (hC : Compatible C) (x y : X) :
    ∃ A : ℝ → Set X, Good C x y A ∧ ∀ B, Good C x y B → B ≤ A → A ≤ B := by
  obtain ⟨A, _, hA, hm⟩ := minimal_good_le h (initial_good h hC x y)
  exact ⟨A, hA, hm⟩

end Bic
