import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Powerset

/-! The dimension decomposition for commuting involutions, indexed by
the subsets on which the simultaneous eigenvalue is negative. -/

namespace RankFour.Signed
open Module

variable {X K E : Type} [Field K] [AddCommGroup E] [Module K E]

private def signsOn (u : X → (End K E)ˣ) (S : Set X) (T : Finset X) : Submodule K E := by
  classical
  exact {
    carrier := {x | ∀ i ∈ S, (u i).val x = if i ∈ T then -x else x}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy i hi
      rw [map_add, hx i hi, hy i hi]
      split <;> simp [add_comm]
    smul_mem' := by
      intro a x hx i hi
      rw [map_smul, hx i hi]
      split <;> simp }

def joint (u : X → (End K E)ˣ) (T : Finset X) : Submodule K E :=
  signsOn u Set.univ T

private theorem mem_signs [dec : DecidableEq X] {u : X → (End K E)ˣ} {S : Set X}
    {T : Finset X} {x : E} :
    x ∈ signsOn u S T ↔ ∀ i ∈ S, (u i).val x = if i ∈ T then -x else x := by
  cases Subsingleton.elim (Classical.typeDecidableEq X) dec
  rfl

theorem mem_joint [DecidableEq X] {u : X → (End K E)ˣ} {T : Finset X} {x : E} :
    x ∈ joint u T ↔ ∀ i, (u i).val x = if i ∈ T then -x else x := by
  simp [joint, mem_signs]

theorem joint_congr (u : X → (End K E)ˣ) (p : Equiv.Perm X) (P : (End K E)ˣ)
    (hp : ∀ i, P * u i = u (p i) * P) (T : Finset X) :
    finrank K (joint u (T.map p.toEmbedding)) = finrank K (joint u T) := by
  classical
  let e : E ≃ₗ[K] E := {
    P.val with
    invFun := P⁻¹.val
    left_inv := fun x => by
      change P⁻¹.val (P.val x) = x
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    right_inv := fun x => by
      change P.val (P⁻¹.val x) = x
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] }
  have iff (x : E) : e x ∈ joint u (T.map p.toEmbedding) ↔ x ∈ joint u T := by
    rw [mem_joint, mem_joint, ← p.forall_congr_right]
    apply forall_congr'
    intro i
    have h : (u (p i)).val (e x) = e ((u i).val x) :=
      congrArg (fun Q : (End K E)ˣ => Q.val x) (hp i).symm
    simp only [h, Finset.mem_map_equiv, p.symm_apply_apply]
    split <;> simp [← map_neg]
  symm
  apply (e.ofSubmodules _ _ ?_).finrank_eq
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [iff]
  exact ⟨fun ⟨z,hz,he⟩ => e.injective he ▸ hz, fun hx => ⟨x,hx,rfl⟩⟩

private theorem split_sign [DecidableEq X] [FiniteDimensional K E]
    (two : (2 : K) ≠ 0) (u : X → (End K E)ˣ) (sq : ∀ i, u i * u i = 1)
    (comm : ∀ i j, u i * u j = u j * u i)
    {a : X} {S T : Finset X} (ha : a ∉ S) (ht : T ⊆ S) :
    finrank K (signsOn u (↑(insert a S) : Set X) T) +
    finrank K (signsOn u (↑(insert a S) : Set X) (insert a T)) =
    finrank K (signsOn u S T) := by
  let V := signsOn u S T
  let A := signsOn u (↑(insert a S) : Set X) T
  let B := signsOn u (↑(insert a S) : Set X) (insert a T)
  let f := (u a).val
  have at' : a ∉ T := fun h => ha (ht h)
  have ma (x : E) : x ∈ A ↔ f x = x ∧ x ∈ V := by
    simp [A,V,f,mem_signs,at']
  have mb (x : E) : x ∈ B ↔ f x = -x ∧ x ∈ V := by
    simp [B,V,f,mem_signs]
    intro _
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp [show i ≠ a from fun h => ha (h ▸ hi)]
  have inf : A ⊓ B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h := ((ma x).mp hx.1).1.symm.trans ((mb x).mp hx.2).1
    exact (smul_eq_zero.mp (show (2 : K) • x = 0 by
      rw [two_smul K, ← eq_neg_iff_add_eq_zero]; exact h)).resolve_left two
  have sup : A ⊔ B = V := by
    refine le_antisymm (sup_le (fun x h => ((ma x).mp h).2) (fun x h => ((mb x).mp h).2)) ?_
    intro x hx
    have ff : f (f x) = x := congrArg (fun Q : (End K E)ˣ => Q.val x) (sq a)
    have hf : f x ∈ V := by
      apply mem_signs.mpr
      intro i hi
      have h : (u i).val (f x) = f ((u i).val x) :=
        congrArg (fun Q : (End K E)ˣ => Q.val x) (comm i a)
      rw [h, mem_signs.mp hx i hi]
      split <;> simp
    have h : x + x ∈ A ⊔ B := by
      refine Submodule.mem_sup.mpr ⟨x + f x, (ma _).mpr ⟨?_,V.add_mem hx hf⟩,
        x - f x, (mb _).mpr ⟨?_, V.sub_mem hx hf⟩, ?_⟩
      · rw [map_add, ff, add_comm]
      · rw [map_sub, ff, neg_sub]
      · abel
    rw [← two_smul K] at h
    simpa only [inv_smul_smul₀ two] using (A ⊔ B).smul_mem (2 : K)⁻¹ h
  have dim := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [sup, inf, finrank_bot, add_zero] at dim
  exact dim.symm

theorem joint_sum [Fintype X] [FiniteDimensional K E]
    (two : (2 : K) ≠ 0) (u : X → (End K E)ˣ) (sq : ∀ i, u i * u i = 1)
    (comm : ∀ i j, u i * u j = u j * u i) :
    ∑ T : Finset X, finrank K (joint u T) = finrank K E := by
  classical
  suffices h : ∀ S : Finset X, ∑ T ∈ S.powerset, finrank K (signsOn u S T) = finrank K E by
    specialize h Finset.univ
    rw [Finset.coe_univ, Finset.powerset_univ] at h
    exact h
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have top : signsOn u (↑(∅ : Finset X) : Set X) ∅ = ⊤ := by ext; simp [mem_signs]
    rw [Finset.powerset_empty, Finset.sum_singleton, top, finrank_top]
  | @insert a S ha ih =>
    have miss (T : Finset X) (ht : T ∈ S.powerset) : a ∉ T :=
      fun h => ha (Finset.mem_powerset.mp ht h)
    have dis : Disjoint S.powerset (S.powerset.image (insert a)) := by
      apply Finset.disjoint_left.mpr
      intro T ht hi
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hi
      exact miss _ ht (Finset.mem_insert_self _ _)
    have inj : Set.InjOn (insert a) (↑S.powerset : Set (Finset X)) := by
      intro T ht U hu he
      simpa only [Finset.erase_insert (miss T ht), Finset.erase_insert (miss U hu)]
        using congrArg (fun s : Finset X => s.erase a) he
    rw [Finset.powerset_insert, Finset.sum_union dis, Finset.sum_image inj,
      ← Finset.sum_add_distrib, ← ih]
    exact Finset.sum_congr rfl fun T ht =>
      split_sign two u sq comm ha (Finset.mem_powerset.mp ht)

end RankFour.Signed
