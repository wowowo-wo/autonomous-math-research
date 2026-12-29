import ComponentCosts.Point

namespace ComponentCosts
open Module

variable {K W E : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {d : ℕ}

private theorem frameSum {X Y : Submodule K W} (h : Disjoint X Y) :
    finrank K ↥(X ⊔ Y) = finrank K X + finrank K Y := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [show X ⊓ Y = ⊥ from disjoint_iff.mp h, finrank_bot, add_zero] at hh
  exact hh

omit [FiniteDimensional K E] in
private theorem frameAxis (he : finrank K E = d)
    {X O I : Submodule K W} (hx : finrank K X = d) (ho : finrank K O = d)
    (hi : finrank K I = d) (hxo : Disjoint X O) (hiX : Disjoint I X)
    (hiO : Disjoint I O) (hiL : I ≤ X ⊔ O)
    (o : E →ₗ[K] W) (hr : LinearMap.range o = O) (hin : Function.Injective o) :
    ∃ x : E →ₗ[K] W, LinearMap.range x = X ∧ LinearMap.range (x + o) = I := by
  have h : I ⊔ X = X ⊔ O := Submodule.eq_of_le_of_finrank_le
    (sup_le hiL le_sup_left) (by rw [frameSum hxo, frameSum hiX, hx, ho, hi])
  let f := I.subtype.coprod X.subtype
  have hl : LinearMap.range o ≤ LinearMap.range f := by
    simp only [f, LinearMap.range_coprod, Submodule.range_subtype, h, hr, le_sup_right]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  let a := g.comp (o.codRestrict (LinearMap.range f) fun v => hl ⟨v, rfl⟩)
  let x := -(X.subtype.comp ((LinearMap.snd K I X).comp a))
  have hsum (v : E) : (x + o) v = (a v).1.val := by
    have ht : f (a v) = o v := congrArg Subtype.val
      (LinearMap.congr_fun hg ⟨o v, hl ⟨v, rfl⟩⟩)
    change (a v).1.val + (a v).2.val = o v at ht
    change -(a v).2.val + o v = _
    rw [← ht, add_comm, add_neg_cancel_right]
  have h1 (v : E) : x v ∈ X := X.neg_mem (a v).2.property
  have h2 (v : E) : (x + o) v ∈ I := hsum v ▸ (a v).1.property
  have h3 (v : E) : o v ∈ O := hr ▸ LinearMap.mem_range_self o v
  refine ⟨x, Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v,rfl⟩; exact h1 v) ?_,
    Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v,rfl⟩; exact h2 v) ?_⟩
  · have hix : Function.Injective x := by
      intro v w heq
      have ht := h2 (v-w)
      rw [LinearMap.add_apply, map_sub x, heq, sub_self, zero_add] at ht
      exact sub_eq_zero.mp (hin ((Submodule.disjoint_def.mp hiO _ ht (h3 _)).trans
        (map_zero o).symm))
    rw [LinearMap.finrank_range_of_inj hix, he, hx]
  · have hii : Function.Injective (x + o) := by
      intro v w heq
      have ht : (x + o) (v-w) = 0 := by rw [map_sub, heq, sub_self]
      rw [LinearMap.add_apply, add_comm, add_eq_zero_iff_eq_neg] at ht
      have ht' : o (v-w) ∈ X := ht.symm ▸ X.neg_mem (h1 (v-w))
      exact sub_eq_zero.mp (hin ((Submodule.disjoint_def.mp hxo _ ht' (h3 _)).trans
        (map_zero o).symm))
    rw [LinearMap.finrank_range_of_inj hii, he, hi]

theorem normalizeFrame (he : finrank K E = d) (hw : finrank K W = 3*d)
    (X Y O I J : Submodule K W) (hx : finrank K X = d) (hy : finrank K Y = d)
    (ho : finrank K O = d) (hi : finrank K I = d) (hj : finrank K J = d)
    (hxy : Disjoint X Y) (hoXY : Disjoint O (X ⊔ Y))
    (hiX : Disjoint I X) (hiO : Disjoint I O) (hjY : Disjoint J Y) (hjO : Disjoint J O)
    (hiL : I ≤ X ⊔ O) (hjL : J ≤ Y ⊔ O) :
    ∃ e : W ≃ₗ[K] (E × E × E), X.map e.toLinearMap = pt 1 0 0 ∧
      Y.map e.toLinearMap = pt 0 1 0 ∧ O.map e.toLinearMap = pt 0 0 1 ∧
      I.map e.toLinearMap = pt 1 0 1 ∧ J.map e.toLinearMap = pt 0 1 1 := by
  let u := LinearEquiv.ofFinrankEq (R := K) E O (he.trans ho.symm)
  let o := O.subtype.comp u.toLinearMap
  have hr : LinearMap.range o = O :=
    (LinearMap.range_comp_of_range_eq_top _ u.range).trans O.range_subtype
  have hin : Function.Injective o := Subtype.val_injective.comp u.injective
  obtain ⟨x, rx, ri⟩ := frameAxis he hx ho hi (hoXY.symm.mono_left le_sup_left)
    hiX hiO hiL o hr hin
  obtain ⟨y, ry, rj⟩ := frameAxis he hy ho hj (hoXY.symm.mono_left le_sup_right)
    hjY hjO hjL o hr hin
  let f := x.coprod (y.coprod o)
  have hs : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    simp only [f, LinearMap.range_coprod, rx, ry, hr, ← sup_assoc]
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [frameSum hoXY.symm, frameSum hxy, finrank_top, hw, hx, hy, ho]
    omega
  have hd : finrank K (E × E × E) = finrank K W := by
    rw [finrank_prod, finrank_prod, he, hw]
    omega
  let e := LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩
  have hmap (T : Submodule K W) (a b c : Module.End K E)
      (ht : LinearMap.range (f.comp (a.prod (b.prod c))) = T) :
      T.map e.symm.toLinearMap = pt a b c := by
    rw [← ht, ← LinearMap.range_comp]
    unfold pt
    congr 1
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply _
  refine ⟨e.symm, hmap _ _ _ _ ?_, hmap _ _ _ _ ?_, hmap _ _ _ _ ?_,
    hmap _ _ _ _ ?_, hmap _ _ _ _ ?_⟩
  all_goals
    first | refine Eq.trans ?_ rx | refine Eq.trans ?_ ry | refine Eq.trans ?_ hr
          | refine Eq.trans ?_ ri | refine Eq.trans ?_ rj
    congr 1
    apply LinearMap.ext
    intro v
    simp [f]

end ComponentCosts
