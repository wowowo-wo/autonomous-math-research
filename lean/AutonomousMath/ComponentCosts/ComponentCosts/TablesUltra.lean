import ComponentCosts.TestSystems
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs

/-! Transfer is equivalent to a unital homomorphism into an ultrapower.
Only the finite operation tables needed by the equations are used. -/
namespace ComponentCosts.Systems

open Module Slots Filter
open scoped Classical

variable {K L : Type} [Field K] [Field L] {d e : ℕ}

private theorem partial_table (tr : Transfers L e K d) (s : Finset (Rep L e)) :
    ∃ f : Rep L e → Rep K d, f 1 = 1 ∧
      ∀ x ∈ s, ∀ y ∈ s, f (x+y) = f x + f y ∧ f (x*y) = f x * f y := by
  classical
  let t := insert (1 : Rep L e) (s ∪
    ((s ×ˢ s).image (fun z => z.1 + z.2) ∪ (s ×ˢ s).image (fun z => z.1 * z.2)))
  let v (x : Rep L e) : Expr t := if h : x ∈ t then .var ⟨x,h⟩ else .const 0
  have read (x : Rep L e) (h : x ∈ t) :
      (v x).eval (fun y : t => y.val) = x := by
    simp [v,h,Expr.eval]
  have base (x : s) : (x : Rep L e) ∈ t := by
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ x.property)
  have pair (x y : s) : (x.val,y.val) ∈ s ×ˢ s :=
    Finset.mem_product.mpr ⟨x.property,y.property⟩
  have add (x y : s) : x.val + y.val ∈ t :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_,pair x y,rfl⟩)))
  have mul (x y : s) : x.val * y.val ∈ t :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_,pair x y,rfl⟩)))
  let p : Unit ⊕ (s × s) ⊕ (s × s) → Expr t
    | .inl _ => v 1
    | .inr (.inl (x,y)) => v (x.val + y.val)
    | .inr (.inr (x,y)) => v (x.val * y.val)
  let q : Unit ⊕ (s × s) ⊕ (s × s) → Expr t
    | .inl _ => .const 1
    | .inr (.inl (x,y)) => .add (v x) (v y)
    | .inr (.inr (x,y)) => .mul (v x) (v y)
  have sol : Solves L e p q := by
    refine ⟨fun x => x.val, ?_⟩
    rintro (_|⟨x,y⟩|⟨x,y⟩)
    · exact (read 1 (Finset.mem_insert_self _ _)).trans (Int.cast_one.symm)
    · simp only [p,q,Expr.eval,read _ (add x y),read _ (base x),read _ (base y)]
    · simp only [p,q,Expr.eval,read _ (mul x y),read _ (base x),read _ (base y)]
  obtain ⟨w,h⟩ := tr _ _ p q sol
  refine ⟨fun x => (v x).eval w, (h (.inl ())).trans Int.cast_one,?_⟩
  intro x hx y hy
  exact ⟨h (.inr (.inl (⟨x,hx⟩,⟨y,hy⟩))),h (.inr (.inr (⟨x,hx⟩,⟨y,hy⟩)))⟩

/-- No extension of the target is needed for a finite source field. -/
theorem hom_of_finite [Finite L] (tr : Transfers L e K d) :
    Nonempty (Rep L e →+* Rep K d) := by
  let : Finite (Rep L e) := Finite.of_injective _ (LinearMap.toMatrixAlgEquiv' (R := L) (n := Fin e)).injective
  let := Fintype.ofFinite (Rep L e)
  obtain ⟨f,h1,h⟩ := partial_table tr Finset.univ
  exact ⟨RingHom.mk' ⟨⟨f,h1⟩,fun x y => (h x (Finset.mem_univ _) y (Finset.mem_univ _)).2⟩
    (fun x y => (h x (Finset.mem_univ _) y (Finset.mem_univ _)).1)⟩

theorem hom_of_transfer (tr : Transfers L e K d) :
    ∃ (ι : Type) (U : Ultrafilter ι), Nonempty (Rep L e →+* Germ (U : Filter ι) (Rep K d)) := by
  classical
  let ι := Finset (Rep L e)
  obtain ⟨U,le⟩ := Ultrafilter.exists_le (atTop : Filter ι)
  choose f h1 h using partial_table tr
  let F (x : Rep L e) : Germ (U : Filter ι) (Rep K d) := ↑(fun s => f s x)
  have both (x y : Rep L e) :
      ∀ᶠ s in (U : Filter ι), f s (x+y) = f s x + f s y ∧ f s (x*y) = f s x * f s y := by
    apply Eventually.filter_mono le
    refine (eventually_ge_atTop ({x,y} : Finset (Rep L e))).mono ?_
    intro s hs
    change ({x,y} : Finset (Rep L e)) ⊆ s at hs
    exact h s x (hs (by simp)) y (hs (by simp))
  have one : F 1 = 1 := Germ.coe_eq.mpr (Eventually.of_forall h1)
  have mul (x y) : F (x*y) = F x * F y :=
    Germ.coe_eq.mpr ((both x y).mono fun _ e => e.2)
  have add (x y) : F (x+y) = F x + F y :=
    Germ.coe_eq.mpr ((both x y).mono fun _ e => e.1)
  exact ⟨ι,U,⟨RingHom.mk' ⟨⟨F,one⟩,mul⟩ add⟩⟩

end ComponentCosts.Systems
