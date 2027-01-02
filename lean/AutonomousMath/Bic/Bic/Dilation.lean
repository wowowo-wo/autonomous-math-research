import Bic.Ray

/-! # Self-similarities on a tight span -/
open Set
noncomputable section
namespace Bic
variable {X : Type*} [MetricSpace X] {α : Type*} {i : α → X}

/-- Dilating on the generators forces a bijective similarity of the hull. -/
theorem Tight.scale (ht : Tight i) (h : Hyper X) {c : ℝ} (hc : 0 < c)
    (f : X → X) (hf : ∀ x y, dist (f x) (f y) ≤ c * dist x y)
    (hd : ∀ a b, dist (f (i a)) (f (i b)) = c * dist (i a) (i b))
    (he : ∀ a, ∃ b, i a = f (i b)) :
    Function.Surjective f ∧ ∀ x y, dist (f x) (f y) = c * dist x y := by
  have hinv (z : X) : ∃ w : X, ∀ a, c * dist w (i a) ≤ dist z (f (i a)) := by
    let S := Set.range fun a => (i a, dist z (f (i a)) / c)
    have hp : PairwiseBalls S := by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      dsimp only
      rw [← add_div,le_div_iff₀ hc,mul_comm,← hd]
      exact through le_rfl le_rfl
    obtain ⟨w,hw⟩ := h S hp
    refine ⟨w,fun a => ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (hw _ ⟨a,rfl⟩)
  constructor
  · intro z
    obtain ⟨w,hw⟩ := hinv z
    refine ⟨w,ht z (f w) (fun a => ?_)⟩
    obtain ⟨b,hb⟩ := he a
    rw [hb]
    exact (hf _ _).trans (hw b)
  have eq (x : X) (a : α) : c * dist x (i a) = dist (f x) (f (i a)) := by
    obtain ⟨w,hw⟩ := hinv (f x)
    have heq := ht x w (fun b => le_of_mul_le_mul_left ((hw b).trans (hf _ _)) hc)
    rw [heq] at hw
    exact le_antisymm (hw _) (hf _ _)
  intro x y
  refine le_antisymm (hf x y) ?_
  rw [mul_comm, ← le_div_iff₀ hc]
  apply ht.test h _ _ (div_nonneg dist_nonneg hc.le)
  intro a
  rw [← mul_le_mul_iff_right₀ hc,mul_add,mul_div_cancel₀ _ hc.ne',eq,eq,dist_comm (f x) (f y)]
  exact dist_triangle _ _ _

/-- Radial contractions through all factors in (0,1]. -/
structure Cone (σ : X → X → ℝ → X) (o : X) : Prop where
  choice : ExtendsBicombing ∅ σ
  onto : ∀ t ∈ I, 0 < t → Function.Surjective fun x => σ o x t
  scaling : ∀ t ∈ I, 0 < t → ∀ x y, dist (σ o x t) (σ o y t) = t * dist x y

namespace Cone
variable {σ : X → X → ℝ → X} {o : X} (h : Cone σ o)
include h

theorem comp (z : X) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    σ o (σ o z a) b = σ o z (b*a) := by
  have e := h.choice.consistent o z 0 zeroI a ha b hb
  rwa [(h.choice.geodesic o z).1,mix,mul_zero,zero_add] at e

theorem inj {t : ℝ} (ht : t ∈ I) (hpos : 0 < t) :
    Function.Injective (fun x => σ o x t) := by
  intro x y he
  apply dist_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left hpos.ne'
  rw [← h.scaling t ht hpos, show σ o x t = σ o y t from he, dist_self]

omit [MetricSpace X] h in
private theorem invI {r : ℝ} (hr : 1 ≤ r) : 1/r ∈ I := by
  exact ⟨div_nonneg zero_le_one (zero_le_one.trans hr),
    (div_le_one (lt_of_lt_of_le zero_lt_one hr)).mpr hr⟩

private theorem through_one (x : X) :
    ∃ z : ℝ → X, z 1 = x ∧
      ∀ R, 1 ≤ R → ∀ a, 0 ≤ a → a ≤ R → σ o (z R) (a/R) = z a := by
  classical
  have h₁ (a : ℝ) : ∃ y, (a ≤ 1 → y = σ o x a) ∧ (1 ≤ a → σ o y (1/a) = x) := by
    rcases le_or_gt a 1 with hl|hr
    · refine ⟨σ o x a,fun _ => rfl,fun hu => ?_⟩
      rw [le_antisymm hl hu,div_one,(h.choice.geodesic o x).2.1,(h.choice.geodesic o x).2.1]
    obtain ⟨y,hy⟩ := h.onto _ (invI hr.le) (div_pos zero_lt_one (zero_lt_one.trans hr)) x
    exact ⟨y,fun ha => (hr.not_ge ha).elim,fun _ => hy⟩
  choose z hz using h₁
  refine ⟨z,((hz _).1 le_rfl).trans (h.choice.geodesic o x).2.1,?_⟩
  intro R hR a ha haR
  have hp := lt_of_lt_of_le zero_lt_one hR
  have ha' : a/R ∈ I := ⟨div_nonneg ha hp.le, (div_le_one hp).mpr haR⟩
  rcases le_total a 1 with hl|hr
  · rw [(hz a).1 hl, ← (hz R).2 hR,h.comp _ (invI hR) ⟨ha,hl⟩,mul_one_div]
  have hpos := lt_of_lt_of_le zero_lt_one hr
  apply h.inj (invI hr) (div_pos zero_lt_one hpos)
  dsimp only
  rw [h.comp _ ha' (invI hr),show 1/a * (a/R) = 1/R by field_simp,
      (hz _).2 hR,(hz _).2 hr]

theorem realizes (x : X) (hx : dist x o = 1) :
    ∃ z : ℝ → X, BasedRay σ o z ∧ z 1 = x := by
  obtain ⟨z,hz,hs⟩ := h.through_one x
  refine ⟨z,⟨?_,?_,?_⟩,hz⟩
  · simpa only [zero_div,(h.choice.geodesic o (z 1)).1] using
      (hs 1 le_rfl 0 le_rfl zero_le_one).symm
  · intro a ha b hb
    let R := max 1 (max a b)
    have hR : 1 ≤ R := le_max_left _ _
    have haR : a ≤ R := le_max_of_le_right (le_max_left _ _)
    have hbR : b ≤ R := le_max_of_le_right (le_max_right _ _)
    have hp := lt_of_lt_of_le zero_lt_one hR
    have hI (u : ℝ) (hu : 0 ≤ u) (huR : u ≤ R) : u/R ∈ I :=
      ⟨div_nonneg hu hp.le,(div_le_one hp).mpr huR⟩
    have he (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huR : u ≤ R) (hvR : v ≤ R) :
        dist (z u) (z v) = |u-v| / R * dist o (z R) := by
      rw [← hs R hR u hu huR,← hs R hR v hv hvR,
        (h.choice.geodesic o (z R)).2.2 _ (hI _ hu huR) _ (hI _ hv hvR),
        ← sub_div,abs_div,abs_of_pos hp]
    have h₀ := hs R hR 0 le_rfl hp.le
    rw [zero_div,(h.choice.geodesic o (z R)).1] at h₀
    have h₁ := he 1 0 zero_le_one le_rfl hR hp.le
    rw [hz,← h₀,hx,sub_zero,abs_one,one_div,inv_mul_eq_div] at h₁
    rw [he a b ha hb haR hbR,div_mul_eq_mul_div,mul_div_assoc,← h₁,mul_one]
  · intro a ha t ht
    let R := max 1 a
    have hR : 1 ≤ R := le_max_left _ _
    have haR : a ≤ R := le_max_right _ _
    have hp := lt_of_lt_of_le zero_lt_one hR
    have hi : a/R ∈ I := ⟨div_nonneg ha hp.le,(div_le_one hp).mpr haR⟩
    rw [← hs R hR a ha haR,h.comp _ hi ht,← mul_div_assoc,
      hs R hR _ (mul_nonneg ht.1 ha) ((mul_le_of_le_one_left ha ht.2).trans haR)]

theorem ray_scale {z w : ℝ → X} (hz : BasedRay σ o z) (hw : BasedRay σ o w)
    (t : ℝ) (ht : 0 ≤ t) : dist (z t) (w t) = t * dist (z 1) (w 1) := by
  rcases eq_or_lt_of_le ht with he|hp
  · rw [← he,hz.1,hw.1,dist_self,zero_mul]
  rcases le_total t 1 with hl|hr
  · have ht' : t ∈ I := ⟨ht,hl⟩
    have he := h.scaling t ht' hp (z 1) (w 1)
    rwa [hz.2.2 1 zero_le_one t ht',hw.2.2 1 zero_le_one t ht',mul_one] at he
  have he := h.scaling _ (invI hr) (div_pos zero_lt_one hp) (z t) (w t)
  rw [hz.2.2 t ht _ (invI hr),hw.2.2 t ht _ (invI hr),div_mul_cancel₀ _ hp.ne'] at he
  rw [he,← mul_assoc,mul_one_div,div_self hp.ne',one_mul]

end Cone
end Bic
