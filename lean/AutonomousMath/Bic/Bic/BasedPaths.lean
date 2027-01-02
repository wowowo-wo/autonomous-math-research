import Bic.HilbertCube

/-! # Identifying the based rays with the infinite stopped-path profiles -/
noncomputable section
open Set
namespace Bic
variable {X : Type*} [MetricSpace X] {σ : X → X → ℝ → X} {o : X}

namespace ExtendsBicombing
variable (h : ExtendsBicombing ∅ σ)

abbrev Rays (h : ExtendsBicombing ∅ σ) (o : X) := (h.comb.radial o).Boundary

lemma negative (v : h.Rays o) (t : ℝ) (ht : t ≤ 0) : v.val.val t = o := by
  rw [← v.val.property t t le_rfl]
  exact h.comb.at_start _ _ ht

theorem based (v : h.Rays o) : BasedRay σ o v.val.val := by
  refine ⟨h.negative v _ le_rfl,?_,?_⟩
  · intro a ha b hb
    rcases le_total a b with h₁|h₁
    · rw [abs_of_nonpos (sub_nonpos.mpr h₁),neg_sub]
      exact (h.comb.radial o).ray_segment v ha h₁
    rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact (h.comb.radial o).ray_segment v hb h₁
  · intro a ha t ht
    rcases ha.eq_or_lt with rfl|ha
    · rw [mul_zero,h.negative v 0 le_rfl]
      exact h.comb.const _ _ ht
    have hs := mul_le_of_le_one_left ha.le ht.2
    have hz := v.val.property (t*a) a hs
    change h.comb.stopped o (v.val.val a) (t*a) = _ at hz
    rw [h.comb.before _ _ (mul_nonneg ht.1 ha.le) (hs.trans_eq (v.property a ha.le).symm),
      v.property a ha.le,mul_div_cancel_right₀ _ ha.ne'] at hz
    exact hz

theorem from_based {z : ℝ → X} (hz : BasedRay σ o z) :
    ∃ v : h.Rays o, ∀ t : ℝ, 0 ≤ t → v.val.val t = z t := by
  let w := fun t => z (max t 0)
  have hn (t : ℝ) (ht : 0 ≤ t) : dist o (w t) = t := by
    unfold w; rw [max_eq_left ht,dist_comm,hz.norm _ ht]
  have hh : (h.comb.radial o).Compatible w := by
    intro t s hts
    change h.comb.stopped o (w s) t = w t
    rcases le_or_gt t 0 with ht|ht
    · rw [h.comb.at_start _ _ ht]
      simp only [w,max_eq_right ht,hz.1]
    have hs := ht.trans_le hts
    rw [h.comb.before _ _ ht.le (hts.trans_eq (hn s hs.le).symm),hn s hs.le]
    change σ o (z (max s 0)) (t/s) = z (max t 0)
    have hq : t/s ∈ I := ⟨div_nonneg ht.le hs.le,(div_le_one hs).mpr hts⟩
    rw [max_eq_left hs.le,max_eq_left ht.le,hz.2.2 s hs.le _ hq,div_mul_cancel₀ _ hs.ne']
  exact ⟨⟨⟨w,hh⟩,hn⟩,fun t ht => congrArg z (max_eq_left ht)⟩

theorem singleton (he : ∃ z, BasedRay σ o z)
    (hu : ∀ z w, BasedRay σ o z → BasedRay σ o w → ∀ r : ℝ, 0 ≤ r → z r = w r) :
    ∃ v : h.Rays o, ∀ w : h.Rays o, w = v := by
  obtain ⟨_,hz⟩ := he
  obtain ⟨v,_⟩ := h.from_based hz
  refine ⟨v,fun w => Subtype.ext (Subtype.ext (funext fun t => ?_))⟩
  rcases le_total 0 t with ht|ht
  · exact hu _ _ (h.based w) (h.based v) t ht
  rw [h.negative w _ ht,h.negative v _ ht]

end ExtendsBicombing
end Bic
