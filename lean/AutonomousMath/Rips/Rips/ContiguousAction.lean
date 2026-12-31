import Rips.ChainAction

namespace Rips.Lower.Ordered
open Classical Finset
noncomputable section

variable {X K : Type} [Field K] [LinearOrder X] {q : ℕ} {A : Finset (Finset X)}

def cylinder (p r : X → X) (u : Bool × X) := if u.1 then r u.2 else p u.2

def strip (p r : X → X) (f : List X → K) : List X → K :=
  prism false true (fun t => f (t.map (cylinder p r)))

omit [LinearOrder X] in
theorem strip_delta (p r : X → X) (f : List X → K) (l : List X) :
    strip p r (delta f) l + delta (strip p r f) l = f (l.map r) - f (l.map p) := by
  have e := prism_delta false true (fun t : List (Bool × X) => f (t.map (cylinder p r))) l
  rw [show delta (fun t => f (t.map (cylinder p r))) = fun t => delta f (t.map (cylinder p r))
    from funext (delta_map f (cylinder p r)),List.map_map,List.map_map] at e
  exact e

theorem prism_mem (l : List X) (u : (List X → K) → List (Bool × X) → K)
    (h : ∀ t : List (Bool × X), t.length = l.length+1 → (∀ x ∈ t, x.2 ∈ l) →
      (fun f => u f t) ∈ spanB K q A) :
    (fun f => prism false true (u f) l) ∈ spanB K q A := by
  induction l generalizing u with
  | nil => exact Submodule.zero_mem _
  | cons x l ih =>
    apply (spanB K q A).sub_mem
      (h ((false,x)::(true,x)::l.map (Prod.mk true)) (by simp) ?_)
      (ih (fun f t => u f ((false,x)::t)) ?_)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · simp
      rcases List.mem_cons.mp hb with rfl|hb
      · simp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact List.mem_cons_of_mem x hy
    · intro t ht hs
      apply h _ (by simp [ht])
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · simp
      exact List.mem_cons_of_mem x (hs b hb)

variable {p r : X → X}

theorem strip_mem (c : Complex A) (h : Touch A p r)
    (l : List X) (hl : l.length = q+1) (hs : tuples A l) :
    (fun f => strip p r (delta (normalize (q+1) f)) l) ∈ spanB K q A := by
  apply prism_mem l (fun f t => delta (normalize (q+1) f) (t.map (cylinder p r)))
  intro t ht ts
  have len : (t.map (cylinder p r)).length = q+2 := by simp [ht,hl]
  have e : (fun f : List X → K => delta (normalize (q+1) f) (t.map (cylinder p r))) =
      (fun f => normalize (q+2) (delta f) (t.map (cylinder p r))) :=
    funext fun f => (normalize_delta _ f _ len).symm
  rw [e]
  have union : l.toFinset.image p ∪ l.toFinset.image r ∈ A := by
    have m := h _ (tuple_face l hl hs)
    rw [Subsingleton.elim (show DecidableEq X from fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq X)] at m
    exact m
  apply normalized_boundary c union _ len
  intro y hy
  obtain ⟨⟨b,x⟩,hx,rfl⟩ := List.mem_map.mp hy
  have hm : x ∈ l.toFinset := List.mem_toFinset.mpr (ts _ hx)
  cases b
  · exact mem_union_left _ (mem_image.mpr ⟨x,hm,rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨x,hm,rfl⟩)

theorem strip_cycle (p r : X → X) (z : chainCycles K q (tuples A)) (f : List X → K) :
    z.val (delta (strip p r f)) = 0 := by
  by_cases h : 0 < q
  · exact z.property.2.2.2 h _
  apply z.property.2.2.1
  intro l hl _
  cases l with
  | nil => rfl
  | cons x t =>
    have ht : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst t
    simp [delta,strip,prism]

theorem action_difference (p r : X → X) (z : chainCycles K q (tuples A)) :
    action K q r z.val - action K q p z.val =
      fun f => z.val (strip p r (delta (normalize (q+1) f))) := by
  let L : (List X → K) →ₗ[K] K :=
    { toFun := z.val
      map_add' := z.property.1
      map_smul' := z.property.2.1 }
  funext f
  change L (lift q r f) - L (lift q p f) = _
  have e : lift q r f - lift q p f =
      strip p r (delta (normalize (q+1) f)) + delta (strip p r (normalize (q+1) f)) :=
    funext fun l => (strip_delta p r (normalize (q+1) f) l).symm
  rw [← map_sub,e,map_add,show L (delta (strip p r (normalize (q+1) f))) = 0 from
    strip_cycle p r z _,add_zero]
  rfl

variable [Fintype X]

omit [LinearOrder X] in
private theorem weights {S : List X → Prop} (z : chainCycles K q S) :
    ∃ w : List X → K, ∀ f, z.val f = ∑ l ∈ simplices q S, f l * w l :=
  ⟨fun l => z.val (Pi.single l 1),chain_coordinates z⟩

theorem touch_difference (c : Complex A) (h : Touch A p r)
    (z : chainCycles K q (tuples A)) :
    action K q r z.val - action K q p z.val ∈ spanB K q A := by
  rw [action_difference]
  obtain ⟨w,hw⟩ := weights z
  have e : (fun f => z.val (strip p r (delta (normalize (q+1) f)))) =
      ∑ l ∈ simplices q (tuples A), w l •
        (fun f => strip p r (delta (normalize (q+1) f)) l) := by
    funext f
    rw [hw,Finset.sum_apply]
    apply sum_congr rfl
    intro l _
    simp only [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e]
  apply Submodule.sum_mem
  intro l hl
  obtain ⟨len,hs⟩ := (mem_simplices _).mp hl
  exact Submodule.smul_mem _ _ (strip_mem c h l len hs)

theorem chain_difference (c : Complex A) (h : Relation.ReflTransGen (Touch A) id p)
    (z : chainCycles K q (tuples A)) :
    action K q p z.val - z.val ∈ spanB K q A := by
  induction h with
  | refl => rw [action_id,sub_self]; exact Submodule.zero_mem _
  | @tail b d _ e ih =>
    rw [← sub_add_sub_cancel _ (action K q b z.val)]
    exact Submodule.add_mem _ (touch_difference c e z) ih

end
end Rips.Lower.Ordered
