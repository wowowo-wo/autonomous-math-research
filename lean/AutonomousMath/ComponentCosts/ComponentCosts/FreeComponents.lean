import ComponentCosts.Components

/-! Unreduced components with block coefficients. Each active vertex
contributes its entire coefficient to its own connected component. -/
namespace ComponentCosts.Observations

open Slots
open scoped Classical
noncomputable section

variable {X I : Type} [MetricSpace X] {m b : ℕ}
  (R : I → Set X) (loc : Fin m ≃ X × Fin b)
  (K : Type) [Field K] (d : ℕ) (i : I) (t : ℝ)

abbrev ActiveVertex := {u : Fin m // (loc u).1 ∈ R i}

def adjacent (u v : ActiveVertex R loc i) : Prop :=
  (loc u.val).2 = (loc v.val).2 ∧ dist (loc u.val).1 (loc v.val).1 ≤ t

abbrev ConnectedClass := Quotient (Relation.EqvGen.setoid (adjacent R loc i t))

def componentOf (u : ActiveVertex R loc i) : ConnectedClass R loc i t :=
  Quotient.mk _ u

omit [MetricSpace X] in
private theorem single_active (u : ActiveVertex R loc i) (w : Fin d → K) :
    Pi.single u.val w ∈ labels R loc K d i :=
  (le_iSup₂_of_le u.val u.property le_rfl :
    LinearMap.range (LinearMap.single K (fun _ : Fin m => Fin d → K) u.val) ≤
      labels R loc K d i) ⟨w,rfl⟩

def vertexBlock (u : ActiveVertex R loc i) (w : Fin d → K) :
    (components R loc K d).act i t :=
  ⟨Pi.single u.val w, single_active R loc K d i u w⟩

private def collectBlocks :
    (Fin m → Fin d → K) →ₗ[K] (ConnectedClass R loc i t → Fin d → K) :=
  LinearMap.lsum K (fun _ : Fin m => Fin d → K) K fun u =>
    if h : (loc u).1 ∈ R i then
      LinearMap.single K (fun _ : ConnectedClass R loc i t => Fin d → K)
        (componentOf R loc i t ⟨u,h⟩)
    else 0

private theorem collect_single (u : ActiveVertex R loc i) (w : Fin d → K) :
    collectBlocks R loc K d i t (Pi.single u.val w) =
      Pi.single (componentOf R loc i t u) w := by
  unfold collectBlocks
  rw [LinearMap.lsum_piSingle, dite_eq_left u.property]
  rfl

private theorem collect_ker :
    kernelAt R loc K d i t ≤ LinearMap.ker (collectBlocks R loc K d i t) := by
  unfold kernelAt edgeSpan
  refine iSup_le fun e => iSup_le fun he => ?_
  rintro _ ⟨w, rfl⟩
  let u : ActiveVertex R loc i := ⟨e.1,he.1.1⟩
  let v : ActiveVertex R loc i := ⟨e.2,he.1.2.1⟩
  have eq : componentOf R loc i t u = componentOf R loc i t v :=
    Quotient.sound (Relation.EqvGen.rel u v (show adjacent R loc i t u v from
      ⟨he.1.2.2, he.2⟩))
  apply LinearMap.mem_ker.mpr
  change collectBlocks R loc K d i t
    ((Pi.single u.val w : Fin m → Fin d → K) - Pi.single v.val w) = 0
  rw [map_sub, collect_single, collect_single, eq, sub_self]

private theorem along_path {u v : ActiveVertex R loc i}
    (p : Relation.EqvGen (adjacent R loc i t) u v) (w : Fin d → K) :
    (Pi.single u.val w : Fin m → Fin d → K) - Pi.single v.val w ∈ kernelAt R loc K d i t := by
  induction p with
  | rel x y h =>
    have he : inside R loc i (x.val,y.val) ∧ radius loc (x.val,y.val) ≤ t :=
      ⟨⟨x.property,y.property,h.1⟩,h.2⟩
    have le : LinearMap.range (difference K (Fin d → K) x.val y.val) ≤
        kernelAt R loc K d i t := le_iSup₂_of_le (x.val,y.val) he le_rfl
    exact le ⟨w,rfl⟩
  | refl => simp
  | symm _ _ _ ih => simpa only [neg_sub] using (kernelAt R loc K d i t).neg_mem ih
  | trans _ _ _ _ _ a b =>
    simpa only [sub_add_sub_cancel] using (kernelAt R loc K d i t).add_mem a b

private def freeMap :
    (components R loc K d).Fiber i t →ₗ[K] (ConnectedClass R loc i t → Fin d → K) :=
  ((components R loc K d).relations i t).liftQ
    ((collectBlocks R loc K d i t).comp (labels R loc K d i).subtype)
    (fun _ hx => collect_ker R loc K d i t hx)

private theorem free_single (u : ActiveVertex R loc i) (w : Fin d → K) :
    freeMap R loc K d i t ((components R loc K d).project i t
      (vertexBlock R loc K d i t u w)) = Pi.single (componentOf R loc i t u) w :=
  collect_single R loc K d i t u w

private theorem free_bijective : Function.Bijective (freeMap R loc K d i t) := by
  let := Fintype.ofFinite (ConnectedClass R loc i t)
  constructor
  · let F := collectBlocks R loc K d i t
    let G : (ConnectedClass R loc i t → Fin d → K) →ₗ[K] (Fin m → Fin d → K) :=
      LinearMap.lsum K (fun _ : ConnectedClass R loc i t => Fin d → K) K
        (fun a => LinearMap.single K (fun _ : Fin m => Fin d → K) a.out.val)
    have good : labels R loc K d i ≤
        (kernelAt R loc K d i t).comap (G.comp F - LinearMap.id) := by
      unfold labels
      refine iSup_le fun u => iSup_le fun hu => ?_
      rintro _ ⟨w,rfl⟩
      let x : ActiveVertex R loc i := ⟨u,hu⟩
      change G (collectBlocks R loc K d i t (Pi.single x.val w)) -
        Pi.single x.val w ∈ kernelAt R loc K d i t
      rw [collect_single]
      unfold G
      rw [LinearMap.lsum_piSingle]
      exact along_path R loc K d i t
        (Quotient.mk_out (s := Relation.EqvGen.setoid (adjacent R loc i t)) x) w
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro q h
    obtain ⟨x,rfl⟩ := (components R loc K d).project_surj i t q
    change F x.val = 0 at h
    have hx : G (F x.val) - x.val ∈ kernelAt R loc K d i t := good x.property
    rw [h, map_zero, zero_sub] at hx
    apply ((components R loc K d).project_zero i t x).mpr
    exact (Submodule.neg_mem_iff _).mp hx
  · let L (a : ConnectedClass R loc i t) : (Fin d → K) →ₗ[K] (components R loc K d).Fiber i t :=
      ((components R loc K d).project i t).comp
        ((LinearMap.single K (fun _ : Fin m => Fin d → K) a.out.val).codRestrict
          (labels R loc K d i) (single_active R loc K d i a.out))
    let H := LinearMap.lsum K (fun _ : ConnectedClass R loc i t => Fin d → K) K L
    have inv : (freeMap R loc K d i t).comp H = LinearMap.id := by
      apply LinearMap.pi_ext
      intro a w
      unfold H
      rw [LinearMap.comp_apply, LinearMap.lsum_piSingle]
      have h := free_single R loc K d i t a.out w
      rw [show componentOf R loc i t a.out = a from a.out_eq] at h
      exact h
    exact fun z => ⟨H z, LinearMap.congr_fun inv z⟩

/-- The fiber is freely generated by the connected components with one
block per component. The forward map sums coefficients in each component. -/
def freeComponents :
    (components R loc K d).Fiber i t ≃ₗ[K] (ConnectedClass R loc i t → Fin d → K) :=
  LinearEquiv.ofBijective _ (free_bijective R loc K d i t)

theorem freeComponents_single (u : ActiveVertex R loc i) (w : Fin d → K) :
    freeComponents R loc K d i t ((components R loc K d).project i t
      (vertexBlock R loc K d i t u w)) = Pi.single (componentOf R loc i t u) w :=
  free_single R loc K d i t u w

variable {i j : I} {s t : ℝ}

private theorem path_mono (hij : R i ⊆ R j) (hst : s ≤ t)
    (u v : ActiveVertex R loc i) (h : Relation.EqvGen (adjacent R loc i s) u v) :
    Relation.EqvGen (adjacent R loc j t) ⟨u.val, hij u.property⟩ ⟨v.val, hij v.property⟩ := by
  induction h with
  | rel _ _ h => exact .rel _ _ ⟨h.1, h.2.trans hst⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

/-- Send a component to the component containing it at the later grade. -/
def componentMap (hij : R i ⊆ R j) (hst : s ≤ t) :
    ConnectedClass R loc i s → ConnectedClass R loc j t :=
  Quotient.map (fun u => ⟨u.val, hij u.property⟩) (path_mono R loc hij hst)

/-- The linear pushforward adds blocks when components merge. -/
def pushComponents (hij : R i ⊆ R j) (hst : s ≤ t) :
    (ConnectedClass R loc i s → Fin d → K) →ₗ[K] (ConnectedClass R loc j t → Fin d → K) :=
  LinearMap.lsum K (fun _ : ConnectedClass R loc i s => Fin d → K) K
    (fun a => LinearMap.single K (fun _ : ConnectedClass R loc j t => Fin d → K)
      (componentMap R loc hij hst a))

theorem pushComponents_single (hij : R i ⊆ R j) (hst : s ≤ t)
    (a : ConnectedClass R loc i s) (w : Fin d → K) :
    pushComponents R loc K d hij hst (Pi.single a w) =
      Pi.single (componentMap R loc hij hst a) w := by
  unfold pushComponents
  exact LinearMap.lsum_piSingle _ _ _ _ _ _

theorem componentFiltration : Filtration R (components R loc K d) := by
  constructor
  · intro i j s t _ hij _
    change labels R loc K d i ≤ labels R loc K d j
    unfold labels
    exact iSup_le fun u => iSup_le fun hu => le_iSup₂_of_le u (hij hu) le_rfl
  · exact fun _ _ _ _ _ hij hst => kernel_mono R loc K d hij hst

/-- Naturality for all range and scale inclusions, expressed as equality
of linear maps on the entire fiber. -/
theorem freeComponents_natural (h : Filtration R (components R loc K d))
    (hs : 0 ≤ s) (hij : R i ⊆ R j) (hst : s ≤ t) :
    (freeComponents R loc K d j t).toLinearMap.comp (h.transition hs hij hst) =
      (pushComponents R loc K d hij hst).comp (freeComponents R loc K d i s).toLinearMap := by
  let e := freeComponents R loc K d i s
  let F := (freeComponents R loc K d j t).toLinearMap.comp (h.transition hs hij hst)
  have eq : F.comp e.symm.toLinearMap = pushComponents R loc K d hij hst := by
    apply LinearMap.pi_ext
    intro a w
    obtain ⟨u,rfl⟩ := Quotient.exists_rep a
    have key : e.symm (Pi.single (componentOf R loc i s u) w) =
        (components R loc K d).project i s (vertexBlock R loc K d i s u w) :=
      e.symm_apply_eq.mpr (freeComponents_single R loc K d i s u w).symm
    change F (e.symm (Pi.single (componentOf R loc i s u) w)) = _
    rw [key, pushComponents_single]
    unfold F
    rw [LinearMap.comp_apply, h.transition_project]
    exact freeComponents_single R loc K d j t ⟨u.val,hij u.property⟩ w
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun eq (e x)
  change F (e.symm (e x)) = _ at hx
  rw [e.symm_apply_apply] at hx
  exact hx

end
end ComponentCosts.Observations
