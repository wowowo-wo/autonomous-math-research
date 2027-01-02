import Bic.Basic

/-! # Convex interpolation along the intersection of a line and the unit square -/

noncomputable section
open Set
namespace Bic

private theorem hit_side {x h : ℝ} (h₀ : 0 < x) (h₁ : x < 1) (hh : h ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (x + r*h = 0 ∨ x + r*h = 1) ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ r → x + s*h ∈ I := by
  have hex : ∃ r : ℝ, 0 < r ∧ (x + r*h = 0 ∨ x + r*h = 1) := by
    rcases lt_or_gt_of_ne hh with hn | hp
    · exact ⟨-x/h, div_pos_of_neg_of_neg (neg_lt_zero.mpr h₀) hn,
        Or.inl (by rw [div_mul_cancel₀ _ hh, add_neg_cancel])⟩
    · exact ⟨(1-x)/h, div_pos (sub_pos.mpr h₁) hp,
        Or.inr (by rw [div_mul_cancel₀ _ hh, add_sub_cancel])⟩
  obtain ⟨r, hr, he⟩ := hex
  refine ⟨r, hr, he, ?_⟩
  intro s hs hsr
  have ht : s/r ∈ I := ⟨div_nonneg hs hr.le, (div_le_one hr).mpr hsr⟩
  have hy : x + r*h ∈ I := he.elim (fun h => h.symm ▸ zeroI) (fun h => h.symm ▸ oneI)
  have heq : mix x (x + r*h) (s/r) = x + s*h := by
    unfold mix
    field_simp
    ring
  rw [← heq]
  exact mix_mem ⟨h₀.le, h₁.le⟩ hy ht

private theorem hit_square {u v p q : ℝ}
    (hu₀ : 0 < u) (hu₁ : u < 1) (hv₀ : 0 < v) (hv₁ : v < 1)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ u + r*p ∈ I ∧ v + r*q ∈ I ∧
      (u + r*p = 0 ∨ u + r*p = 1 ∨ v + r*q = 0 ∨ v + r*q = 1) := by
  obtain ⟨r, hr, her, hru⟩ := hit_side hu₀ hu₁ hp
  obtain ⟨s, hs, hes, hsv⟩ := hit_side hv₀ hv₁ hq
  rcases le_total r s with h | h
  · exact ⟨r, hr, hru r hr.le le_rfl, hsv r hr.le h, her.imp_right Or.inl⟩
  · exact ⟨s, hs, hru s hs.le h, hsv s hs.le le_rfl, Or.inr (Or.inr hes)⟩

private theorem mix_opposite {r s : ℝ} (h : 0 < r + s) (x p : ℝ) :
    mix (x + r * -p) (x + s * p) (r / (r+s)) = x := by
  unfold mix
  field_simp
  ring

/-- It suffices to check a convex predicate on the points where the line
meets the boundary of the square. -/
theorem clip {a b c d : ℝ} (P : ℝ → ℝ → Prop)
    (hconv : ∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I, ∀ z ∈ I, P u v → P w z →
      ∀ t ∈ I, P (mix u w t) (mix v z t))
    (hedge : ∀ u ∈ I, ∀ v ∈ I, mix a b u = mix c d v →
      (u=0 ∨ u=1 ∨ v=0 ∨ v=1) → P u v)
    (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) (he : mix a b u = mix c d v) :
    P u v := by
  by_cases hbd : u = 0 ∨ u = 1 ∨ v = 0 ∨ v = 1
  · exact hedge u hu v hv he hbd
  by_cases hab : b = a
  · subst b
    rw [mix_same] at he
    have h₀ := hedge 0 zeroI v hv (by rw [mix_zero]; exact he) (Or.inl rfl)
    have h₁ := hedge 1 oneI v hv (by rw [mix_one]; exact he) (Or.inr (Or.inl rfl))
    have hm : mix 0 1 u = u := by simp [mix]
    simpa only [hm, mix_same] using hconv _ zeroI _ hv _ oneI _ hv h₀ h₁ u hu
  by_cases hcd : d = c
  · subst d
    rw [mix_same] at he
    have h₀ := hedge u hu 0 zeroI (by rw [mix_zero]; exact he) (Or.inr (Or.inr (Or.inl rfl)))
    have h₁ := hedge u hu 1 oneI (by rw [mix_one]; exact he) (Or.inr (Or.inr (Or.inr rfl)))
    have hm : mix 0 1 v = v := by simp [mix]
    simpa only [hm, mix_same] using hconv _ hu _ zeroI _ hu _ oneI h₀ h₁ v hv
  have hu₀ := lt_of_le_of_ne hu.1 (fun e => hbd (Or.inl e.symm))
  have hu₁ := lt_of_le_of_ne hu.2 (fun e => hbd (Or.inr (Or.inl e)))
  have hv₀ := lt_of_le_of_ne hv.1 (fun e => hbd (Or.inr (Or.inr (Or.inl e.symm))))
  have hv₁ := lt_of_le_of_ne hv.2 (fun e => hbd (Or.inr (Or.inr (Or.inr e))))
  have hp := sub_ne_zero.mpr hcd
  have hq := sub_ne_zero.mpr hab
  obtain ⟨r, hr, hru, hrv, hbr⟩ := hit_square hu₀ hu₁ hv₀ hv₁ (neg_ne_zero.mpr hp) (neg_ne_zero.mpr hq)
  obtain ⟨s, hs, hsu, hsv, hbs⟩ := hit_square hu₀ hu₁ hv₀ hv₁ hp hq
  have her : mix a b (u + r * -(d-c)) = mix c d (v + r * -(b-a)) := by
    unfold mix at he ⊢
    linarith only [he]
  have hes : mix a b (u + s * (d-c)) = mix c d (v + s * (b-a)) := by
    unfold mix at he ⊢
    linarith only [he]
  have hrs := add_pos hr hs
  have ht : r / (r+s) ∈ I :=
    ⟨(div_pos hr hrs).le, (div_le_one hrs).mpr (le_add_of_nonneg_right hs.le)⟩
  have hc := hconv _ hru _ hrv _ hsu _ hsv (hedge _ hru _ hrv her hbr)
    (hedge _ hsu _ hsv hes hbs) _ ht
  rwa [mix_opposite hrs, mix_opposite hrs] at hc

end Bic
