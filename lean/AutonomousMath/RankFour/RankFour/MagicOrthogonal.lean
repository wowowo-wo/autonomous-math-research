import RankFour.MagicBasis
import Mathlib.Analysis.InnerProductSpace.Basic

namespace RankFour.Magic

open scoped InnerProductSpace

variable {K E V : Type} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [NormedAddCommGroup V] [InnerProductSpace K V]

private theorem inner_combine (A : Outcome → E →ₗ[K] V)
    (orth : ∀ i j x y, ⟪A i x, A j y⟫_K = if i = j then ⟪x,y⟫_K else 0)
    (a b : Vertex) (x y : E) :
    ⟪combine A a x, combine A b y⟫_K = (dot a b : K) * ⟪x,y⟫_K := by
  have read (i : Outcome) : ⟪A i x, combine A b y⟫_K = (weight b i : K) * ⟪x,y⟫_K := by
    rcases i with ⟨_|_, _|_⟩ <;>
      simp [combine, inner_add_right, inner_smul_right, orth]
  conv => lhs; lhs; unfold combine
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_smul_left,
    map_intCast, read, dot, Int.cast_add, Int.cast_mul, add_mul, mul_assoc]

theorem orthogonal_upper (X : Outcome → E →ₗ[K] V)
    (axis : ∀ i j x y, ⟪X i x, X j y⟫_K = if i = j then ⟪x,y⟫_K else 0)
    (T : (Module.End K E)ˣ) (iso : ∀ x y, ⟪T.val x, T.val y⟫_K = ⟪x,y⟫_K) :
    ∃ P : Vertex → E →ₗ[K] V,
      (∀ i, Function.Injective (P i)) ∧
      (∀ i j, j ∈ neighbors i → ∀ x y, ⟪P i x, P j y⟫_K = 0) ∧
      (∀ i, P ((false,0),i) = X i) ∧
      (∀ x, P (output false) x = X (false,false) x - X (true,false) (T.val x)) ∧
      (∀ x, P (output true) x = X (false,false) x + X (true,false) (T.val x)) := by
  let R (i : Outcome) : (Module.End K E)ˣ := if i = (true,false) then -T else 1
  let A (i : Outcome) := (X i).comp (R i).val
  have orth (i j : Outcome) (x y : E) :
      ⟪A i x, A j y⟫_K = if i = j then ⟪x,y⟫_K else 0 := by
    unfold A
    rw [LinearMap.comp_apply, LinearMap.comp_apply, axis]
    split
    · next h =>
        subst j
        unfold R
        split <;> simp [iso]
    · rfl
  let U (a : Vertex) : (Module.End K E)ˣ := if a.1 = (false,0) then R a.2 else 1
  let P (a : Vertex) := (combine A a).comp (U a)⁻¹.val
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro i
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have eq := inner_combine A orth i i ((U i)⁻¹.val x) ((U i)⁻¹.val x)
    change ⟪P i x, P i x⟫_K = _ at eq
    rw [hx, inner_zero_left, norm_dot] at eq
    have zero := inner_self_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left
      (norm_ne (K := K) (by norm_num) i))
    have step : (U i).val ((U i)⁻¹.val x) = x := LinearMap.congr_fun (U i).val_inv x
    rw [← step, zero, map_zero]
  · intro i j adj x y
    unfold P
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inner_combine A orth, zero_dot i j adj,
      Int.cast_zero, zero_mul]
  · intro i
    unfold P
    rw [combine_eq]
    change ((X i).comp (R i).val).comp (R i)⁻¹.val = _
    rw [LinearMap.comp_assoc, show (R i).val.comp (R i)⁻¹.val = LinearMap.id from
      (R i).val_inv, LinearMap.comp_id]
  · intro x
    unfold P
    rw [(combine_output A).1]
    simp [A, U, R, output, sub_eq_add_neg]
  · intro x
    unfold P
    rw [(combine_output A).2]
    simp [A, U, R, output]

end RankFour.Magic
