import Bic.Balls

/-! # Convex dependence of distance to admissible fibers -/
open Set
noncomputable section
namespace Bic
variable {X : Type*} [MetricSpace X]

def NearConvex (A : ℝ → Set X) (p : ℝ → X) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ I, ∀ v ∈ I, ∀ r s : ℝ,
    Hits (A a) (p u) r → Hits (A b) (p v) s → ∀ t ∈ I,
      Hits (A (mix a b t)) (p (mix u v t)) (mix r s t)

def FarConvex (A : ℝ → Set X) (p : ℝ → X) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ I, ∀ v ∈ I, ∀ r s : ℝ,
    Caps (A a) (p u) r → Caps (A b) (p v) s → ∀ t ∈ I,
      Caps (A (mix a b t)) (p (mix u v t)) (mix r s t)

structure Good (C : Set (ℝ → X)) (x y : X) (A : ℝ → Set X) : Prop where
  ne : ∀ t ∈ I, (A t).Nonempty
  adm : ∀ t ∈ I, Admissible (A t)
  bd : ∀ t ∈ I, ∀ z ∈ A t, dist z x ≤ t * dist x y ∧ dist z y ≤ (1-t)*dist x y
  near : ∀ p ∈ C, NearConvex A p

def seeds (C : Set (ℝ → X)) (x y : X) (t : ℝ) : Set (X × ℝ) :=
  {b | ∃ p ∈ C, ∃ u ∈ I, ∃ v ∈ I,
    b = (p (mix u v t), mix (dist x (p u)) (dist y (p v)) t)}

def initial (C : Set (ℝ → X)) (x y : X) (t : ℝ) : Set X :=
  {z | Holds (seeds C x y t) z}

variable {C : Set (ℝ → X)} {x y : X}

theorem seed_pairs (hC : Compatible C) {t : ℝ} (ht : t ∈ I) :
    PairwiseBalls (seeds C x y t) := by
  rintro _ ⟨p,hp,u,hu,v,hv,rfl⟩ _ ⟨q,hq,a,ha,b,hb,rfl⟩
  apply (hC.2 _ hp _ hq _ hu _ hv _ ha _ hb _ ht).trans
  apply (mix_mono ht (through (le_refl (dist x (p u))) (le_refl (dist x (q a))))
    (through (le_refl (dist y (p v))) (le_refl (dist y (q b))))).trans
  simp only [mix]
  exact le_of_eq (by ring)

theorem mix_affine (a b c d t : ℝ) :
    mix a b (mix c d t) = mix (mix a b c) (mix a b d) t := by
  unfold mix; ring

theorem initial_good (h : Hyper X) (hC : Compatible C) (x y : X) :
    Good C x y (initial C x y) := by
  constructor
  · exact fun _ ht => h _ (seed_pairs hC ht)
  · exact fun _ _ => admissible_balls _
  · intro t ht z hz
    have hh (w : X) : dist z w ≤ mix (dist x w) (dist y w) t :=
      hz _ ⟨_, hC.1 w, _, zeroI, _, zeroI, rfl⟩
    constructor
    · simpa [mix, dist_comm y x] using hh x
    · simpa [mix] using hh y
  intro q hq a ha b hb u hu v hv r s h₁ h₂ t ht
  obtain ⟨z,hz,hz'⟩ := h₁
  obtain ⟨w,hw,hw'⟩ := h₂
  have h₀ := mix_mono ht (dist_nonneg.trans hz') (dist_nonneg.trans hw')
  rw [mix_same] at h₀
  apply balls_hit h (seed_pairs hC (mix_mem ha hb ht)) h₀
  rintro _ ⟨p,hp,c,hc,d,hd,rfl⟩
  simp only [mix_affine c d a b t]
  apply (hC.2 _ hq _ hp _ hu _ hv _ (mix_mem hc hd ha) _ (mix_mem hc hd hb) _ ht).trans
  have he (l : ℝ) : (p (mix c d l), mix (dist x (p c)) (dist y (p d)) l) ∈
      seeds C x y l := ⟨_,hp,_,hc,_,hd,rfl⟩
  apply (mix_mono ht (through hz' (hz _ (he a))) (through hw' (hw _ (he b)))).trans
  simp only [mix]
  exact le_of_eq (by ring)

end Bic
