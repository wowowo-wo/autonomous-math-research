import LevelTrees.ClosureUnique

/-! # Transport of a common weighted MST to a larger ambient space -/

namespace LevelTrees
open Upper Finset
open scoped Classical
noncomputable section

variable {V W : Type} [DecidableEq W] {i : V → W}
  {d d' : Table V} {D D' : Table W} {A : Finset V} {T U : Edges V}

def imageEdges (i : V → W) (T : Edges V) : Edges W := T.image (Prod.map i i)

theorem image_join (i : V → W) {x y : V} (h : Joined T x y) :
    Joined (imageEdges i T) (i x) (i y) := by
  intro P stable
  exact h (fun v => P (i v)) (fun e he => stable _ (mem_image_of_mem (Prod.map i i) he))

theorem image_span (i : V → W) (h : Span T A) : Span (imageEdges i T) (A.image i) := by
  constructor
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := h.inside p hp
    exact ⟨mem_image_of_mem i hx,mem_image_of_mem i hy⟩
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact image_join i (h.join u hu v hv)

theorem IsTree.image (h : IsTree T A) (hi : Function.Injective i) :
    IsTree (imageEdges i T) (A.image i) := by
  refine ⟨image_span i h.toSpan, ?_⟩
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨c,sep,uniq⟩ := h.cuts p hp
  let C := Function.extend i c (fun _ => false)
  have eq (x) : C (i x) = c x := hi.extend_apply _ _ _
  refine ⟨C, by simpa only [Prod.map_fst,Prod.map_snd,eq] using sep, ?_⟩
  intro j hj cross
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  simp only [Prod.map_fst,Prod.map_snd,eq] at cross
  exact congrArg (Prod.map i i) (uniq q hq cross)

theorem span_preimage (hi : Function.Injective i) {S : Edges W}
    (h : Span S (A.image i)) : ∃ T : Edges V, Span T A ∧ imageEdges i T = S := by
  let T := (A ×ˢ A).filter fun p => Prod.map i i p ∈ S
  have eq : imageEdges i T = S := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hp).2
    intro he
    obtain ⟨hu,hv⟩ := h.inside e he
    obtain ⟨u,hu,p⟩ := mem_image.mp hu
    obtain ⟨v,hv,q⟩ := mem_image.mp hv
    have pq : Prod.map i i (u,v) = e := Prod.ext p q
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,pq.symm ▸ he⟩,pq⟩
  refine ⟨T,⟨fun e he => mem_product.mp (mem_filter.mp he).1,?_⟩,eq⟩
  intro x hx y hy P stable
  let P' := Function.extend i P (fun _ => False)
  have law (v) : P' (i v) = P v := hi.extend_apply _ _ _
  have inv (e) (he : e ∈ S) : P' e.1 ↔ P' e.2 := by
    rw [← eq] at he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    simpa only [Prod.map_fst,Prod.map_snd,law] using stable p hp
  simpa only [law] using h.join (i x) (mem_image_of_mem _ hx) (i y) (mem_image_of_mem _ hy) P' inv

theorem image_length (hi : Function.Injective i) (h : Span T A)
    (dist : ∀ x ∈ A, ∀ y ∈ A, D (i x) (i y) = d x y) :
    length D (imageEdges i T) = length d T := by
  rw [length,imageEdges,sum_image (hi.prodMap hi).injOn]
  refine sum_congr rfl fun p hp => ?_
  exact dist _ (h.inside p hp).1 _ (h.inside p hp).2

private theorem image_named (i : V → W) (T : Edges V) (x y : W) :
    Named (imageEdges i T) x y ↔ ∃ u v, i u = x ∧ i v = y ∧ Named T u v := by
  constructor
  · rintro (h|h)
    · obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
      exact ⟨u,v,congrArg Prod.fst e,congrArg Prod.snd e,.inl hu⟩
    obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
    exact ⟨v,u,congrArg Prod.snd e,congrArg Prod.fst e,.inr hu⟩
  rintro ⟨u,v,rfl,rfl,(h|h)⟩
  · exact .inl (mem_image_of_mem (Prod.map i i) h)
  exact .inr (mem_image_of_mem (Prod.map i i) h)

private theorem image_named_eq (i : V → W)
    (h : ∀ x y, x ≠ y → (Named U x y ↔ Named T x y)) (x y : W) (ne : x ≠ y) :
    Named (imageEdges i U) x y ↔ Named (imageEdges i T) x y := by
  rw [image_named,image_named]
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  refine and_congr_right fun p => and_congr_right fun q => h u v ?_
  exact fun e => ne (p.symm.trans ((congrArg i e).trans q))

variable [Fintype V] [Fintype W]

theorem mst_image (hi : Function.Injective i)
    (dist : ∀ x ∈ A, ∀ y ∈ A, D (i x) (i y) = d x y) :
    mst D (A.image i) = mst d A := by
  apply le_antisymm
  · obtain ⟨T,hT,eq⟩ := (mst_best d A).1
    exact ((mst_best D _).2 _ (image_span i hT)).trans_eq ((image_length hi hT dist).trans eq)
  obtain ⟨S,hS,eq⟩ := (mst_best D (A.image i)).1
  obtain ⟨T,hT,rfl⟩ := span_preimage hi hS
  exact ((mst_best d A).2 T hT).trans_eq ((image_length hi hT dist).symm.trans eq)

theorem Same.map_on (h : Same d d' A) (i : V → W) (hi : Function.Injective i)
    (dist : ∀ x ∈ A, ∀ y ∈ A, D (i x) (i y) = d x y)
    (dist' : ∀ x ∈ A, ∀ y ∈ A, D' (i x) (i y) = d' x y) :
    Same D D' (A.image i) := by
  obtain ⟨T,tree,best,best',agree,unique⟩ := h
  refine ⟨imageEdges i T,tree.image hi,?_,?_,?_,?_⟩
  · rw [image_length hi tree.toSpan dist, mst_image hi dist,best]
  · rw [image_length hi tree.toSpan dist', mst_image hi dist',best']
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨u,v⟩ := tree.inside _ hp
    exact (dist _ u _ v).trans ((agree p hp).trans (dist' _ u _ v).symm)
  intro S hS opt
  obtain ⟨U,hU,rfl⟩ := span_preimage hi hS
  rw [image_length hi hU dist, image_length hi hU dist',
    mst_image hi dist,mst_image hi dist'] at opt
  exact image_named_eq i (unique U hU opt)

theorem Same.map (h : Same d d' A) (i : V → W) (hi : Function.Injective i)
    (dist : ∀ x y, D (i x) (i y) = d x y)
    (dist' : ∀ x y, D' (i x) (i y) = d' x y) : Same D D' (A.image i) :=
  h.map_on i hi (fun x _ y _ => dist x y) (fun x _ y _ => dist' x y)

omit [DecidableEq W] [Fintype W] in
theorem Same.empty (d d' : Table V) : Same d d' ∅ := by
  have no (U : Edges V) (h : Span U ∅) : U = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun e he => notMem_empty _ (h.inside e he).1)
  have best (D : Table V) : length D ∅ = mst D ∅ := by
    obtain ⟨U,h,e⟩ := (mst_best D ∅).1
    rwa [no U h] at e
  refine ⟨∅,⟨⟨?_,?_⟩,?_⟩,best d,best d',?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  intro U h _ x y _
  rw [no U h]

omit [DecidableEq W] [Fintype W] in
theorem Same.mst_eq (h : Same d d' A) : mst d A = mst d' A := by
  obtain ⟨T,_,p,q,e,_⟩ := h
  rw [← p,← q]
  exact sum_congr rfl e

omit [DecidableEq W] [Fintype W] in
theorem Same.symm (h : Same d d' A) : Same d' d A := by
  obtain ⟨T,t,p,q,e,u⟩ := h
  exact ⟨T,t,q,p,fun j hj => (e j hj).symm,fun U hU z => u U hU z.symm⟩

end
end LevelTrees
