import Light.TwinOpen

namespace Light.Twin
open Set

theorem range_lenses {B Y : Type*} [MetricSpace B] [MetricSpace Y]
    (M : MeshSystem B) {f : B → Y} {C : ℝ} {L : NNReal}
    (hf : LipschitzWith L f) (hc : 0 < C) (h : Controls f C)
    {s : ℝ} (hs : 0 < s) (es : ∀ j x y, M.E j x y → dist x y ≤ M.d j * s) (n : ℕ) :
    ∃ w : B, ∃ r : ℝ, 0 < r ∧ r < 1/((n:ℝ)+1) ∧ ∃ K : ℝ, 0 ≤ K ∧ K ≤ (L:ℝ) ∧
      ∃ b u v : Y, Lens K (M.τ / s / (2*C)) (1/((n:ℝ)+1)) r (f w) b u v := by
  obtain ⟨K,hK,hb,hm⟩ := almost_max M hf
  have boundK : K / s ≤ (L:ℝ) := by
    apply (div_le_iff₀ hs).mpr
    by_contra! big
    obtain ⟨k,hk⟩ := hm _ (sub_pos.mpr big)
    obtain ⟨x,y,e,lt⟩ := hk k le_rfl
    rw [sub_sub_cancel] at lt
    apply lt.not_ge
    exact (hf.dist_le_mul x y).trans ((mul_le_mul_of_nonneg_left (es k x y e)
      L.coe_nonneg).trans_eq (by ring))
  let δ : ℝ := 1/((n:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  let c := M.τ / (2*C)
  have hp := M.pos
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨k,hk⟩ := hm _ (mul_pos hd hs)
  obtain ⟨l,g,sm,he⟩ := M.fine_after k (min (δ/s) c) (lt_min (div_pos hd hs) cp)
  let j := k+l
  have dj := M.level_pos j
  obtain ⟨x,y,e,hxy⟩ := hk j (by omega)
  obtain ⟨S,a,b,ch,sep,paths⟩ := M.transverse _ g _ _ e 0 (M.d j) (sub_zero _)
  have split : ∃ u ∈ S, ∃ v ∈ S, c*M.d j < dist (f u) (f v) := by
    by_contra! small
    have bound := h (c*M.d j) (mul_pos cp dj) (f '' S) (by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      exact small u hu v hv) a b
      ⟨mem_image_of_mem _ ch.1,Relation.ReflTransGen.mono (fun _ _ h =>
        ⟨h.1.trans (mul_le_mul_of_nonneg_right (he.trans (min_le_right _ _)) dj.le),
          mem_image_of_mem _ h.2⟩) _ _ ch.2⟩
    have hEq : C * (c*M.d j) = M.τ*M.d j / 2 := by unfold c;field_simp
    linarith [mul_pos hp dj]
  have cap (z) (hz : z ∈ S) : dist (f x) (f z) ≤ K*M.d j/2 ∧
      dist (f z) (f y) ≤ K*M.d j/2 := by
    obtain ⟨_,r,mid⟩ := paths z hz
    obtain ⟨A,D⟩ := path_slopes r (hb _) _ _ mid
    exact ⟨A.trans_eq (by ring),D.trans_eq (by ring)⟩
  obtain ⟨u,hu,v,hv,hsep⟩ := split
  refine ⟨x,M.d j*s,mul_pos dj hs,(lt_div_iff₀ hs).mp (sm.trans_le (min_le_left _ _)),
    K/s,div_nonneg hK hs.le,boundK,f y,f u,f v,?_⟩
  unfold Lens
  rw [show K/s * (M.d j*s) = K*M.d j by field_simp,
      show (K/s - δ)*(M.d j*s) = (K-δ*s)*M.d j by field_simp,
      show M.τ/s/(2*C)*(M.d j*s) = c*M.d j by unfold c; field_simp]
  exact ⟨hxy,hb _ _ _ e,hsep,(cap u hu).1,(cap u hu).2,cap v hv⟩

end Light.Twin
