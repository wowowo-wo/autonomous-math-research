import IntervalLink.CutPrefix
import IntervalLink.CutBridge

/-! # Serving the next interval of crossing distances -/

namespace IntervalLink.Cut

open Finset OrderDual

variable {V : Type*} [LinearOrder V] {A B S : Finset V} {d : V → V → ℝ}
  {E F L R : Finset (V × V)} {x y : V} {t r z s : ℝ} {c : V → Prop}

def Cross (d : V → V → ℝ) (A B : Finset V) (E : Finset (V × V)) (q r : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, d x y ≤ r →
    ∀ c, ConstantOn d E x y (q * d x y) c → (c x ↔ c y)

theorem restrict_color (hc : ConstantOn d E x y t c) (hF : F ⊆ E)
    {a b : V} (ha : x ≤ a) (hb : b ≤ y) (h : s ≤ t) :
    ConstantOn d F a b s c :=
  fun i j hij hi hj hdist => hc i j (hF hij) ⟨ha.trans hi.1, hi.2.trans hb⟩
    ⟨ha.trans hj.1, hj.2.trans hb⟩ (hdist.trans h)

private theorem prefix_color {W : Type*} [LinearOrder W] {key : V → W} {p : W}
    (hc : ConstantOn d E x y t c) (hF : F ⊆ E) (h : s ≤ t)
    (hpos : ∀ i ∈ A, key i ≤ p → i ∈ Set.Icc x y) :
    Respects d A key F s p c :=
  fun i hi j hj hip hjp hij hdist => hc i j (hF hij) (hpos i hi hip) (hpos j hj hjp)
    (hdist.trans h)

/-- Add only the prefix constraints and bridges needed in `(r,t]`. -/
theorem advance (hd : Metric d) (hA : A ⊆ S) (hB : B ⊆ S)
    (hab : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (hL : Nearest d A toDual L) (hR : Nearest d B id R)
    (hLE : L ⊆ E) (hRE : R ⊆ E) (he : Cross d A B E (2 + 8 * z) r)
    (hr : 0 < r) (hz : 0 < z) (hz' : z ≤ 1 / 2) (ht : t = r * (1 + z)) :
    ∃ D : Finset (V × V), E ⊆ D ∧ D.card ≤ E.card + 6 * budget d S z t ∧
      Cross d A B D (2 + 8 * z) t := by
  have hz1 : z ≤ 1 := by linarith
  have htt : 0 < t := ht.symm ▸ mul_pos hr (by linarith)
  have hz2 := mul_le_mul_of_nonneg_left hz1 hz.le
  have hzt : z * t ≤ r := by
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left (show z * (1 + z) ≤ 1 by linarith) hr.le]
  let s := (2 + 2 * z) * t
  have hlo : z * t ≤ s := by unfold s; linarith [mul_pos hz htt]
  have hhi : s ≤ 4 * t := by unfold s; linarith [mul_le_mul_of_nonneg_right hz1 htt.le]
  obtain ⟨F, hF, left⟩ := prefix_step hd hA toDual.injective hL htt hz hz1 hlo hhi
  obtain ⟨G, hG, right⟩ := prefix_step hd hB Function.injective_id hR htt hz hz1 hlo hhi
  obtain ⟨H, hH, middle⟩ := bridges hd hA hB htt hz hz1 hzt
  let D := E ∪ (F ∪ (G ∪ H))
  have hED : E ⊆ D := subset_union_left
  have hFD : L ∪ F ⊆ D :=
    union_subset (hLE.trans hED) (subset_union_left.trans subset_union_right)
  have hGD : R ∪ G ⊆ D := union_subset (hRE.trans hED)
    (subset_union_left.trans (subset_union_right.trans subset_union_right))
  have hHD : H ⊆ D := subset_union_right.trans (subset_union_right.trans subset_union_right)
  refine ⟨D, hED, ?_, ?_⟩
  · unfold D
    have := card_union_le E (F ∪ (G ∪ H))
    have := card_union_le F (G ∪ H)
    have := card_union_le G H
    omega
  intro x hx y hy hxy c hc
  rcases le_or_gt (d x y) r with hsmall | hlarge
  · exact he x hx y hy hsmall c (restrict_color hc hED le_rfl le_rfl le_rfl)
  have hst : s ≤ (2 + 8 * z) * d x y := by
    have hcoef : (2 + 2 * z) * (1 + z) ≤ 2 + 8 * z := by linarith
    unfold s
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_right hcoef hr.le,
      mul_le_mul_of_nonneg_left hlarge.le (show 0 ≤ 2 + 8 * z by linarith)]
  obtain ⟨a, ha, b, hb, hxa, hby, hda, hdab, hmid⟩ := middle x hx y hy hxy
  have hdb : d b y ≤ s := by
    unfold s
    linarith [hd.tri b a y, hd.tri a x y, hd.symm a b, hd.symm a x]
  have hleft : c x ↔ c a := left (toDual x) c
    (prefix_color hc hFD hst (fun i hi hip => ⟨hip, (hab i hi y hy).le⟩))
    x hx a ha le_rfl hxa (hda.trans hlo)
  have hright : c b ↔ c y := right y c
    (prefix_color hc hGD hst (fun i hi hip => ⟨(hab x hx i hi).le, hip⟩))
    b hb y hy hby le_rfl hdb
  refine hleft.trans (Iff.trans ?_ hright)
  rcases hmid with hprev | hedge
  · have hdist := mul_le_mul_of_nonneg_left (hprev.trans hlarge.le)
      (show 0 ≤ 2 + 8 * z by linarith)
    exact he a ha b hb hprev c (restrict_color hc hED hxa hby hdist)
  · have hdist : d a b ≤ s := by unfold s; linarith [mul_pos hz htt]
    exact hc a b (hHD hedge) ⟨hxa, (hab a ha y hy).le⟩ ⟨(hab x hx b hb).le, hby⟩
      (hdist.trans hst)

end IntervalLink.Cut
