import RankFour.FiniteReduction
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Finite models of word equations with a single inequation.
Reduce entries of both generators and inverses, preserving one
nonzero entry of the difference between the word and the identity. -/

namespace RankFour.Visible

private theorem lift_map {α G H : Type} [Group G] [Group H] (f : G →* H)
    (u : α → G) (w : FreeGroup α) :
    FreeGroup.lift (f ∘ u) w = f (FreeGroup.lift u w) := by
  have h : FreeGroup.lift (f ∘ u) = f.comp (FreeGroup.lift u) := by
    ext a
    simp
  rw [h]
  rfl

private abbrev Mat (d : ℕ) (K : Type) := Matrix (Fin d) (Fin d) K

private theorem entries {α K : Type} [Finite α] [Field K] {d : ℕ} (v : α → (Mat d K)ˣ) :
    ∃ (R : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ R) (u : α → (Mat d R)ˣ),
      Units.map R.val.toRingHom.mapMatrix.toMonoidHom ∘ u = v := by
  let c (p : α × Fin d × Fin d) := (v p.1).val p.2.1 p.2.2
  let c' (p : α × Fin d × Fin d) := (v p.1).inv p.2.1 p.2.2
  let R := Algebra.adjoin ℤ (Set.range c ∪ Set.range c')
  let f : Mat d R →+* Mat d K := R.val.toRingHom.mapMatrix
  let A (a : α) : Mat d R := Matrix.of fun i j =>
    ⟨(v a).val i j, Algebra.subset_adjoin (Or.inl ⟨(a,i,j), rfl⟩)⟩
  let B (a : α) : Mat d R := Matrix.of fun i j =>
    ⟨(v a).inv i j, Algebra.subset_adjoin (Or.inr ⟨(a,i,j), rfl⟩)⟩
  have inj : Function.Injective f := Matrix.map_injective (f := R.val) Subtype.val_injective
  have af (a : α) : f (A a) = (v a).val := rfl
  have bf (a : α) : f (B a) = (v a).inv := rfl
  let u (a : α) : (Mat d R)ˣ :=
    ⟨A a, B a, inj (by rw [map_mul, af, bf, Units.val_inv, map_one]),
      inj (by rw [map_mul, af, bf, Units.inv_val, map_one])⟩
  exact ⟨R, Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range c).union (Set.finite_range c')), u, funext fun _ => Units.ext rfl⟩

private theorem separate {R : Type} [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R]
    {d : ℕ} (M : (Mat d R)ˣ) (hne : M ≠ 1) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (f : R →+* k),
      Units.map f.mapMatrix.toMonoidHom M ≠ 1 := by
  obtain ⟨i,j,ne⟩ : ∃ i j, M.val i j ≠ (1 : Mat d R) i j := by
    by_contra! eq
    exact hne (Units.ext (Matrix.ext eq))
  obtain ⟨k, field, fin, f, hn⟩ := finite_reduction (sub_ne_zero.mpr ne)
  refine ⟨k, field, fin, f, fun he => hn ?_⟩
  have eq := congrArg Units.val he
  change f.mapMatrix M.val = (1 : Mat d k) at eq
  rw [map_sub, sub_eq_zero]
  change f.mapMatrix M.val i j = f.mapMatrix (1 : Mat d R) i j
  rw [eq, map_one]

private theorem matrix_model {α K : Type} [Finite α] [Field K] {d : ℕ}
    (u : α → (Module.End K (Fin d → K))ˣ) :
    ∃ (A : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ A) (m : α → (Mat d A)ˣ),
      ∀ w : FreeGroup α,
        (FreeGroup.lift m w = 1 ↔ FreeGroup.lift u w = 1) ∧
        (FreeGroup.lift m w = -1 ↔ FreeGroup.lift u w = -1) := by
  classical
  let e := Units.mapEquiv (LinearMap.toMatrixAlgEquiv' (R := K) (n := Fin d)).toMulEquiv
  obtain ⟨A,fg,m,h⟩ := entries (e.toMonoidHom ∘ u)
  let incl : (Mat d A)ˣ →* (Mat d K)ˣ := Units.map A.val.toRingHom.mapMatrix.toMonoidHom
  have inj : Function.Injective incl :=
    Units.map_injective (Matrix.map_injective (f := A.val) Subtype.val_injective)
  have hmap (x) : incl (FreeGroup.lift m x) = e.toMonoidHom (FreeGroup.lift u x) := by
    rw [← lift_map, ← lift_map e.toMonoidHom, ← h]
  refine ⟨A, fg, m, fun w => ?_⟩
  have neg (x : (Mat d A)ˣ) : incl (-x) = -(incl x) :=
    Units.ext (map_neg (A.val.toRingHom.mapMatrix) x.val)
  have neg' (x) : e.toMonoidHom (-x) = -(e.toMonoidHom x) :=
    Units.ext (map_neg (LinearMap.toMatrixAlgEquiv' (R := K) (n := Fin d)) x.val)
  have inj' : Function.Injective e.toMonoidHom := e.injective
  constructor
  · rw [← inj.eq_iff, hmap, map_one, ← inj'.eq_iff (a := FreeGroup.lift u w), map_one]
  · rw [← inj.eq_iff, hmap, neg, map_one, ← inj'.eq_iff (a := FreeGroup.lift u w), neg', map_one]

theorem finite_model {α β K : Type} [Finite α] [Field K] {d : ℕ}
    (R : β → FreeGroup α) (w : FreeGroup α) (u : α → (Module.End K (Fin d → K))ˣ)
    (rel : ∀ b, FreeGroup.lift u (R b) = 1) (ne : FreeGroup.lift u w ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (v : α → Q),
      (∀ b, FreeGroup.lift v (R b) = 1) ∧ FreeGroup.lift v w ≠ 1 := by
  classical
  obtain ⟨A,fg,m,h⟩ := matrix_model u
  have rel' (b) := (h (R b)).1.mpr (rel b)
  have ne' := mt (h w).1.mp ne
  obtain ⟨k,field,fin,f,hn⟩ := separate _ ne'
  let red : (Mat d A)ˣ →* (Mat d k)ˣ := Units.map f.mapMatrix.toMonoidHom
  refine ⟨(Mat d k)ˣ, inferInstance, Fintype.ofFinite _, red ∘ m, fun b => ?_, ?_⟩
  · rw [lift_map, rel', map_one]
  · rw [lift_map]
    exact hn

/-- Specialization to a finite field of odd characteristic at the same size. -/
theorem specialize_signs {α β K : Type} [Finite α] [Field K] (two : (2 : K) ≠ 0)
    {d : ℕ} (hd : 0 < d) (W : β → FreeGroup α) (neg : β → Bool)
    (u : α → (Module.End K (Fin d → K))ˣ)
    (rel : ∀ b, (FreeGroup.lift u (W b)).val = if neg b then -1 else 1) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (v : α → (Module.End k (Fin d → k))ˣ),
      (2 : k) ≠ 0 ∧ (-1 : (Module.End k (Fin d → k))ˣ) ≠ 1 ∧
      ∀ b, FreeGroup.lift v (W b) = if neg b then -1 else 1 := by
  classical
  obtain ⟨A,fg,m,h⟩ := matrix_model u
  have ne : (-1 : (Mat d A)ˣ) ≠ 1 := by
    intro eq
    let i : Fin d := ⟨0,hd⟩
    have h0 := congrArg (fun X : (Mat d A)ˣ => X.val i i) eq
    change -(1 : Mat d A) i i = (1 : Mat d A) i i at h0
    simp only [Matrix.one_apply_eq] at h0
    have h1 : -(1 : K) = 1 := congrArg A.val h0
    exact two (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact h1)
  obtain ⟨k,field,fin,f,hn⟩ := separate _ ne
  let red : (Mat d A)ˣ →* (Mat d k)ˣ := Units.map f.mapMatrix.toMonoidHom
  have nred : red (-1) = -1 := Units.ext (by
    change f.mapMatrix (-1 : Mat d A) = -1
    rw [map_neg, map_one])
  let e := Units.mapEquiv (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin d)).symm.toMulEquiv
  have ns : e.toMonoidHom (-1) = -1 := Units.ext (by
    change (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin d)).symm (-1) = -1
    rw [map_neg,map_one])
  have ne' : (-1 : (Module.End k (Fin d → k))ˣ) ≠ 1 := by
    intro eq
    apply hn
    apply e.injective
    change e.toMonoidHom (red (-1)) = e.toMonoidHom 1
    rw [nred,ns,eq,map_one]
  refine ⟨k,field,fin,e.toMonoidHom ∘ (red ∘ m),?_,ne',fun b => ?_⟩
  · intro h2
    apply ne'
    apply Units.ext
    apply LinearMap.ext
    intro x
    funext i
    change -x i = x i
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  · rw [lift_map, lift_map]
    have hv := rel b
    split at hv <;> rename_i hb
    · rw [ite_eq_left hb, (h (W b)).2.mpr (Units.ext hv), nred, ns]
    · rw [ite_eq_right hb, (h (W b)).1.mpr (Units.ext hv), map_one, map_one]

/-- A finite group witnesses prescribed signs in positive dimension. -/
theorem finite_signs {α β K : Type} [Finite α] [Field K] (two : (2 : K) ≠ 0)
    {d : ℕ} (hd : 0 < d) (W : β → FreeGroup α) (neg : β → Bool)
    (u : α → (Module.End K (Fin d → K))ˣ)
    (rel : ∀ b, (FreeGroup.lift u (W b)).val = if neg b then -1 else 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (j : Q) (v : α → Q),
      j ≠ 1 ∧ j * j = 1 ∧ (∀ x, j * x = x * j) ∧
      ∀ b, FreeGroup.lift v (W b) = if neg b then j else 1 := by
  classical
  obtain ⟨k,field,fin,v,_,ne,ok⟩ := specialize_signs two hd W neg u rel
  have : Finite (Module.End k (Fin d → k))ˣ := Finite.of_injective _
    (Units.mapEquiv (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin d)).toMulEquiv).injective
  exact ⟨(Module.End k (Fin d → k))ˣ,inferInstance,Fintype.ofFinite _, -1, v, ne,
    Units.ext (by simp), fun x => Units.ext (by simp), ok⟩

end RankFour.Visible
