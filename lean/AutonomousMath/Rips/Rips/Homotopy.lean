import Rips.Realize

namespace Rips
open Classical Finset
noncomputable section
variable {X : Type} [Fintype X] {K : Finset (Finset X)} {f g : X → X}

private theorem segment_mem (h : Touch K f g) (w : Space K) (t : unitInterval) :
    (fun y => (1 - t.val) * push f w.val y + t.val * push g w.val y) ∈ Space K := by
  obtain ⟨hp,hs,s,hk,hz⟩ := w.property
  refine ⟨fun y => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (push_nonneg f hp y))
    (mul_nonneg t.property.1 (push_nonneg g hp y)),?_,_,h s hk,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,push_sum,push_sum,hs]
    ring
  · intro y hy
    dsimp only
    rw [push_zero f hz (fun e => hy (mem_union_left _ e)),
        push_zero g hz (fun e => hy (mem_union_right _ e))]
    ring

theorem touch_homotopic (h : Touch K f g) (u v : C(↥(Space K), ↥(Space K)))
    (hu : ∀ w, (u w).val = push f w.val) (hv : ∀ w, (v w).val = push g w.val) :
    ContinuousMap.Homotopic u v := by
  refine ⟨{ toFun := fun p => ⟨_,segment_mem h p.2 p.1⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro y
    have ct : Continuous (fun p : unitInterval × ↥(Space K) => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have cw : Continuous (fun p : unitInterval × ↥(Space K) => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ct).mul ((continuous_apply y).comp
      ((continuous_push f).comp cw))).add
      (ct.mul ((continuous_apply y).comp ((continuous_push g).comp cw)))
  · intro w
    apply Subtype.ext
    rw [hu]
    funext y
    simp
  · intro w
    apply Subtype.ext
    rw [hv]
    funext y
    simp

theorem chain_homotopic (h : Relation.ReflTransGen (Touch K) id f)
    (u v : C(↥(Space K), ↥(Space K)))
    (hu : ∀ w, (u w).val = w.val) (hv : ∀ w, (v w).val = push f w.val) :
    ContinuousMap.Homotopic u v := by
  induction h generalizing v with
  | refl =>
    have e : u = v := by
      apply ContinuousMap.ext
      intro w
      exact Subtype.ext (by rw [hu,hv,push_id])
    rw [e]
  | @tail f g _ h ih =>
    have mem (w : Space K) : push f w.val ∈ Space K := by
      simpa using segment_mem h w 0
    let a : C(↥(Space K), ↥(Space K)) :=
      ⟨fun w => ⟨_,mem w⟩,((continuous_push f).comp continuous_subtype_val).subtype_mk mem⟩
    exact (ih a (fun _ => rfl)).trans (touch_homotopic h a v (fun _ => rfl) hv)

end
end Rips
