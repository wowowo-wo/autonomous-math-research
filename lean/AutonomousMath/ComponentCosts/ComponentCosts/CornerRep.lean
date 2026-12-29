import ComponentCosts.Width
import Mathlib.Data.Matrix.Composition

/-! Restricting the action to one diagonal summand gives the precise change of width. -/
namespace ComponentCosts.Systems

open Module
open scoped Classical

variable {K L : Type} [Field K] [Field L] {d e : ℕ}

private theorem rank_corner (he : 0 < e) (u : Fin e → Fin e → Rep K d)
    (total : (∑ j, u j j) = 1)
    (mul : ∀ i j k l, u i j * u k l = if j = k then u i l else 0) (i : Fin e) :
    finrank K (LinearMap.range (u i i)) = d / e := by
  let A := LinearMap.range (u i i)
  let f : (Fin e → A) →ₗ[K] (Fin d → K) :=
    ∑ j, (u j i).comp (A.subtype.comp (LinearMap.proj j))
  have eval (w : Fin e → A) : f w = ∑ j, u j i (w j) := LinearMap.sum_apply _ _ _
  have same (w : A) : u i i w = w.val := by
    obtain ⟨x,hx⟩ := w.property
    rw [← hx, ← mul_apply_eq_comp, mul, ite_eq_left rfl]
  have left (j : Fin e) (w : Fin e → A) : u i j (f w) = (w j).val := by
    rw [eval,map_sum,Finset.sum_eq_single j]
    · rw [← mul_apply_eq_comp,mul,ite_eq_left rfl,same]
    · intro k _ h
      rw [← mul_apply_eq_comp,mul,ite_eq_right h.symm]
      rfl
    · simp
  have inj : Function.Injective f := by
    intro v w h
    funext j
    apply Subtype.ext
    rw [← left,← left,h]
  have sur : Function.Surjective f := by
    intro x
    have mem (j : Fin e) : u i j x ∈ A := by
      refine ⟨u i j x,?_⟩
      rw [← mul_apply_eq_comp,mul,ite_eq_left rfl]
    refine ⟨fun j => ⟨_,mem j⟩,?_⟩
    rw [eval]
    change (∑ j, u j i (u i j x)) = _
    simp only [← mul_apply_eq_comp,mul,ite_true,← LinearMap.sum_apply,total,one_apply_eq_self]
  have eq := (LinearEquiv.ofBijective f ⟨inj,sur⟩).finrank_eq
  have hd : e * finrank K A = d := by simpa [finrank_pi_fintype] using eq
  exact (Nat.mul_div_cancel_left (finrank K A) he).symm.trans (congrArg (· / e) hd)

theorem restrict_corner (he : 0 < e) (f : Rep L e →+* Rep K d) :
    Nonempty (L →+* Rep K (d / e)) := by
  let i : Fin e := ⟨0,he⟩
  let u (j k : Fin e) := f (standard L e j k)
  have hu := standard_units L e
  have rank : finrank K (LinearMap.range (u i i)) = d / e := by
    apply rank_corner he
    · simp only [u,← map_sum,hu.1,map_one]
    · intro j k l m
      simp only [u,← map_mul,hu.2,apply_ite f,map_zero]
  let A := LinearMap.range (u i i)
  let t := f.comp (algebraMap L (Rep L e))
  have mem (a : L) (x : Fin d → K) (hx : x ∈ A) : t a x ∈ A := by
    obtain ⟨y,rfl⟩ := hx
    refine ⟨t a y,?_⟩
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp]
    exact LinearMap.congr_fun (by
      change f _ * f _ = f _ * f _
      rw [← map_mul,← map_mul]
      exact congrArg f (Algebra.commutes a (standard L e i i)).symm) y
  let g : L →+* End K A := {
    toFun := fun a => (t a).restrict (mem a)
    map_one' := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (LinearMap.congr_fun (map_one t) x.val)
    map_zero' := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (LinearMap.congr_fun (map_zero t) x.val)
    map_add' := fun a b => LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (map_add t a b) x.val)
    map_mul' := fun a b => LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (map_mul t a b) x.val) }
  let v := LinearEquiv.ofFinrankEq (R := K) A (Fin (d / e) → K) (by simpa using rank)
  exact ⟨v.conjRingEquiv.toRingHom.comp g⟩

theorem extend_corner (dvd : e ∣ d) (f : L →+* Rep K (d / e)) :
    Nonempty (Rep L e →+* Rep K d) := by
  let g : L →+* Matrix (Fin (d / e)) (Fin (d / e)) K :=
    Matrix.toLinAlgEquiv'.symm.toRingEquiv.toRingHom.comp f
  let v : Fin e × Fin (d / e) ≃ Fin d :=
    finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' dvd))
  let a := Matrix.compRingEquiv (Fin e) (Fin (d / e)) K
  let b := Matrix.reindexAlgEquiv K K v
  refine ⟨Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp
    (b.toRingEquiv.toRingHom.comp (a.toRingHom.comp
      (g.mapMatrix.comp Matrix.toLinAlgEquiv'.symm.toRingEquiv.toRingHom)))⟩

end ComponentCosts.Systems
