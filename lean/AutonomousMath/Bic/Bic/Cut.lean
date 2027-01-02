import Bic.Families
import Bic.Clip

/-! # Cutting a strip of the time interval -/
open Set
noncomputable section
namespace Bic
variable {X : Type*} [MetricSpace X] {C : Set (ℝ → X)}
  {x y : X} {A : ℝ → Set X} {p q : ℝ → X}

def cuts (p : ℝ → X) (a b u v r s l : ℝ) : Set (X × ℝ) :=
  {e | ∃ t ∈ I, mix a b t = l ∧ e = (p (mix u v t), mix r s t)}

variable {a b u v r s : ℝ}

theorem box_compare (hpq : Joint p q)
    {c d i j m n : ℝ} (hu : u ∈ I) (hv : v ∈ I) (hi : i ∈ I) (hj : j ∈ I)
    (hb : ∀ t ∈ I, ∀ k ∈ I, mix a b t = mix c d k →
      (t = 0 ∨ t = 1 ∨ k = 0 ∨ k = 1) →
      dist (p (mix u v t)) (q (mix i j k)) ≤ mix r s t + mix m n k)
    (t : ℝ) (ht : t ∈ I) (k : ℝ) (hk : k ∈ I) (he : mix a b t = mix c d k) :
    dist (p (mix u v t)) (q (mix i j k)) ≤ mix r s t + mix m n k := by
  apply clip (fun z w => dist (p (mix u v z)) (q (mix i j w)) ≤
    mix r s z + mix m n w) _ hb _ ht _ hk he
  intro f hf g hg l hl o ho h₁ h₂ w hw
  rw [mix_affine u v, mix_affine i j]
  apply (hpq _ (mix_mem hu hv hf) _ (mix_mem hu hv hl) _
    (mix_mem hi hj hg) _ (mix_mem hi hj ho) _ hw).trans
  apply (mix_mono hw h₁ h₂).trans
  exact le_of_eq (by unfold mix; ring)

theorem make_cut (h : Hyper X) (hC : Compatible C) (hA : Good C x y A)
    (hp : p ∈ C) (ha : a ∈ I) (hb : b ∈ I) (hu : u ∈ I) (hv : v ∈ I)
    (hr : Caps (A a) (p u) r) (hs : Caps (A b) (p v) s) :
    Good C x y (fun l => A l ∩ {z | Holds (cuts p a b u v r s l) z}) := by
  have hits (t : ℝ) (ht : t ∈ I) :
      Hits (A (mix a b t)) (p (mix u v t)) (mix r s t) := by
    obtain ⟨z,hz⟩ := hA.ne a ha
    obtain ⟨w,hw⟩ := hA.ne b hb
    exact hA.near _ hp _ ha _ hb _ hu _ hv _ _ ⟨z,hz,hr z hz⟩ ⟨w,hw,hs w hw⟩ _ ht
  have ends (t : ℝ) (ht : t = 0 ∨ t = 1) :
      Caps (A (mix a b t)) (p (mix u v t)) (mix r s t) := by
    rcases ht with rfl|rfl
    · simpa using hr
    · simpa using hs
  have ne (l : ℝ) (hl : l ∈ I) :
      (A l ∩ {z | Holds (cuts p a b u v r s l) z}).Nonempty := by
    apply cap_family h (hA.adm l hl) (hA.ne l hl)
    · rintro _ ⟨t,ht,et,rfl⟩ _ ⟨k,hk,ek,rfl⟩
      apply box_compare (hC.2 _ hp _ hp) hu hv hu hv _ _ ht _ hk (et.trans ek.symm)
      intro f hf g hg he hbd
      by_cases hf' : f=0 ∨ f=1
      · obtain ⟨z,hz,e⟩ := hits g hg
        rw [← he] at hz
        exact through (ends _ hf' _ hz) e
      · have hg' : g=0 ∨ g=1 := (or_assoc.mpr hbd).resolve_left hf'
        obtain ⟨z,hz,e⟩ := hits f hf
        rw [he] at hz
        exact through e (ends _ hg' _ hz)
    · rintro _ ⟨t,ht,rfl,rfl⟩
      exact hits t ht
  refine ⟨ne, fun l hl => adm_inter (hA.adm l hl) _,
    fun l hl z hz => hA.bd l hl z hz.1, ?_⟩
  intro q hq c hc d hd i hi j hj m n h₁ h₂ k hk
  obtain ⟨z,⟨hz,ez⟩,dz⟩ := h₁
  obtain ⟨w,⟨hw,ew⟩,dw⟩ := h₂
  have hq' (f : ℝ) (hf : f ∈ I) :=
    hA.near q hq c hc d hd i hi j hj m n ⟨z,hz,dz⟩ ⟨w,hw,dw⟩ f hf
  apply hit_inter h (hA.adm _ (mix_mem hc hd hk)) (ne _ (mix_mem hc hd hk)) (hq' k hk)
  rintro _ ⟨t,ht,et,rfl⟩
  apply box_compare (hC.2 _ hq _ hp) hi hj hu hv _ _ hk _ ht et.symm
  intro f hf g hg he hbd
  rcases hbd with rfl|rfl|hbd
  · rw [mix_zero] at he
    simp only [mix_zero]
    exact through dz (ez _ ⟨g,hg,he.symm,rfl⟩)
  · rw [mix_one] at he
    simp only [mix_one]
    exact through dw (ew _ ⟨g,hg,he.symm,rfl⟩)
  · obtain ⟨l,hl,e⟩ := hq' f hf
    rw [he] at hl
    exact through e (ends _ hbd _ hl)

theorem far_convex (h : Hyper X) (hC : Compatible C) (hA : Good C x y A)
    (hmin : ∀ B, Good C x y B → B ≤ A → A ≤ B) (hp : p ∈ C) : FarConvex A p := by
  intro a ha b hb u hu v hv r s hr hs t ht z hz
  have he := hmin _ (make_cut h hC hA hp ha hb hu hv hr hs) (fun _ _ hw => hw.1)
  exact (he _ hz).2 _ ⟨t,ht,rfl,rfl⟩

end Bic
