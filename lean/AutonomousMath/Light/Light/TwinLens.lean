import Light.TwinSlope

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

variable {B Y : Type*} [MetricSpace B] [MetricSpace Y]

/-- Two separated near-midpoints of a segment of almost maximal slope. -/
def Lens (K c δ r : ℝ) (a b u v : Y) : Prop :=
  (K-δ)*r < dist a b ∧ dist a b ≤ K*r ∧ c*r < dist u v ∧
  dist a u ≤ K*r/2 ∧ dist u b ≤ K*r/2 ∧ dist a v ≤ K*r/2 ∧ dist v b ≤ K*r/2

theorem small_lenses (M : MeshSystem B) {f : B → Y} {C : ℝ} {L : NNReal}
    (hf : LipschitzWith L f) (hc : 0 < C) (h : Controls f C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, 0 < t →
      ∃ r : ℝ, 0 < r ∧ r < t ∧ ∃ a b u v : Y, Lens K c δ r a b u v := by
  obtain ⟨K,hK,hb,hm⟩ := almost_max M hf
  let c := M.τ / (2*C)
  have hp := M.pos
  have cp : 0 < c := by unfold c; positivity
  refine ⟨K,hK,c,cp,?_⟩
  intro δ hd t ht
  obtain ⟨k,hk⟩ := hm δ hd
  obtain ⟨l,g,hs,he⟩ := M.fine_after k (min t c) (lt_min ht cp)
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
  exact ⟨_,dj,hs.trans_le (min_le_left _ _),_,_,_,_,hxy,hb _ _ _ e,hsep,
    (cap u hu).1,(cap u hu).2,cap v hv⟩

end
end Light.Twin
