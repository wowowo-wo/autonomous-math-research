import ComponentCosts.Slots
import ComponentCosts.Spans

/-! Choosing the dimensions of the birth spaces without enumerating
dimension vectors. The ambient dimension is the total budget. -/

namespace ComponentCosts.Slots

open Module
open scoped Classical

variable {K W B E I J : Type} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup B] [Module K B] [AddCommGroup E] [Module K E] [Fintype I]

def Affordable (H : I → B →ₗ[K] W) (T : J → E →ₗ[K] W)
    (uses : J → Finset I) (r : ℕ) : Prop :=
  ∃ U : I → Submodule K W, (∑ i, finrank K (U i)) ≤ r ∧
    (∀ i, U i ≤ LinearMap.range (H i)) ∧
    ∀ j, LinearMap.range (T j) ≤ ⨆ i ∈ uses j, U i

variable {V : Type} [AddCommGroup V] [Module K V]

def Certificate (V : Type) [AddCommGroup V] [Module K V]
    (H : I → B →ₗ[K] W) (T : J → E →ₗ[K] W) (uses : J → Finset I) : Prop :=
  ∃ (Z : I → V →ₗ[K] W) (P : I → End K V)
    (X : I → V →ₗ[K] B) (Y : J → I → E →ₗ[K] V),
    (∀ i, (H i).comp (X i) = Z i) ∧
    (∀ i j, (Z i).comp (P j) = if i = j then Z i else 0) ∧
    ∀ j, (∑ i ∈ uses j, (Z i).comp (Y j i)) = T j

theorem certificate_iff [FiniteDimensional K V] [FiniteDimensional K W]
    (H : I → B →ₗ[K] W) (T : J → E →ₗ[K] W) (uses : J → Finset I) :
    Certificate V H T uses ↔ Affordable H T uses (finrank K V) := by
  constructor
  · rintro ⟨Z,P,X,Y,hx,hp,hy⟩
    refine ⟨fun i => LinearMap.range (Z i),
      (slots_iff (V := V) _).mpr ⟨Z,P,fun _ => rfl,hp⟩,?_,?_⟩
    · exact fun i => (factors_range (H i) (Z i)).mpr ⟨X i,hx i⟩
    · exact fun j => (factors_sum Z (T j) (uses j)).mpr ⟨Y j,hy j⟩
  · rintro ⟨U,cost,valid,cover⟩
    obtain ⟨Z,P,ranges,hp⟩ := (slots_iff (V := V) U).mp cost
    have Xexists (i : I) : ∃ X, (H i).comp X = Z i :=
      (factors_range _ _).mp (by rw [ranges]; exact valid i)
    have Yexists (j : J) :
        ∃ Y : I → E →ₗ[K] V, (∑ i ∈ uses j, (Z i).comp (Y i)) = T j := by
      apply (factors_sum Z (T j) (uses j)).mp
      simp only [ranges]
      exact cover j
    choose X hx using Xexists
    choose Y hy using Yexists
    exact ⟨Z,P,X,Y,hx,hp,hy⟩

end ComponentCosts.Slots
