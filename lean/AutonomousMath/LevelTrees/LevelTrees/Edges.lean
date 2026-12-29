import LevelTrees.Survive
import LevelTrees.ClosureCuts

/-! # Updating edge sets and charges after one substitution -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section
variable {V E U J : Type} [Fintype J] {H D : ℝ} {B h : ℕ}
  (N : Net V E) (e : E) (A : Device U J H D B h)

variable [Fintype E]

section
omit [Fintype J]

def spliceSet (e : E) (S : Finset E) (T : Finset J) : Finset (Remaining e ⊕ J) :=
  (univ.filter (fun i : Remaining e => i.val ∈ S)).disjSum T

theorem left_set {e : E} {S : Finset E} {T : Finset J} {i : Remaining e} :
    Sum.inl i ∈ spliceSet e S T ↔ i.val ∈ S := by simp [spliceSet]

theorem right_set {e : E} {S : Finset E} {T : Finset J} {j : J} :
    Sum.inr j ∈ spliceSet e S T ↔ j ∈ T := by simp [spliceSet]

theorem old_set (e : E) (S : Finset E) :
    ((univ.filter (fun i : Remaining e => i.val ∈ S)).image Subtype.val) = S.erase e := by
  ext i
  rw [mem_image,mem_erase]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨j.property, (mem_filter.mp h).2⟩
  · rintro ⟨hne,h⟩
    exact ⟨⟨i,hne⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem count_set (e : E) (S : Finset E) (T : Finset J) :
    (spliceSet e S T).card = (S.erase e).card + T.card := by
  rw [spliceSet, card_disjSum, ← old_set]
  rw [card_image_of_injective _ Subtype.val_injective]

end

theorem sum_set (he : N.w e = H) (S : Finset E) (T : Finset J) :
    ∑ i ∈ spliceSet e S T, (N.splice e A he).w i =
    (∑ i ∈ S.erase e, N.w i) + ∑ j ∈ T, A.N.w j := by
  rw [spliceSet, sum_disjSum, ← old_set, sum_image (Subtype.val_injective.injOn)]
  rfl

theorem charge (he : N.w e = H) (S : Finset E) (hS : e ∈ S) (T : Finset J) :
    ∑ i ∈ spliceSet e S T, (N.splice e A he).w i =
    (∑ i ∈ S, N.w i) - H + ∑ j ∈ T, A.N.w j := by
  rw [sum_set, sum_erase_eq_sub hS, he]
namespace Device
def direct : Finset J := univ.filter (fun j => A.N.c j (L U) ≠ A.N.c j (R U))

theorem direct_charge : ∑ j ∈ A.direct, A.N.w j = H := by
  rw [direct, sum_filter]
  simpa only [Net.full, ite_not] using A.length

theorem active_charge : ∑ j ∈ A.act, A.N.w j = (B : ℝ) * D := by
  rw [sum_congr rfl (g := fun _ => D) (fun j hj => (A.active j hj).1),
    sum_const, A.many, nsmul_eq_mul]

theorem both_charge : ∑ j ∈ A.direct ∪ A.act, A.N.w j = H + (B : ℝ) * D := by
  rw [sum_union, direct_charge, active_charge]
  exact disjoint_left.mpr fun i hi ha => (mem_filter.mp hi).2 (A.side i ha)
end Device

end
end LevelTrees
