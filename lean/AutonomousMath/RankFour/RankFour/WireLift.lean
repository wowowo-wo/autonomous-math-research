import RankFour.WireContract
import RankFour.CycleGlue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Extend using three independent summands in each decoder kernel. -/

namespace RankFour.Wiring
open Module

variable {ι D : Type} {U : ι → Set ι} (w : Wiring U D)
  {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {d r : ℕ}

private theorem frame (X : E →ₗ[K] V) (Y : V →ₗ[K] E)
    (h : Y.comp X = LinearMap.id) (dim : 4 * finrank K E ≤ finrank K V) :
    ∃ (A : Fin 3 → E →ₗ[K] V) (B : Fin 3 → V →ₗ[K] E),
      (∀ i j, (B i).comp (A j) = if i = j then LinearMap.id else 0) ∧
      (∀ i, Y.comp (A i) = 0) ∧ (∀ i, (B i).comp X = 0) := by
  have bound : finrank K (Fin 3 → E) ≤ finrank K Y.ker := by
    rw [finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have := Y.finrank_range_add_finrank_ker
    have := Submodule.finrank_le Y.range
    omega
  obtain ⟨f,inj⟩ := finrank_le_iff_exists_linearMap.mp bound
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let p := (LinearMap.id - X.comp Y).codRestrict Y.ker (by
    intro v
    change Y (v - X (Y v)) = 0
    rw [map_sub, ← LinearMap.comp_apply, h, LinearMap.id_apply, sub_self])
  have hp (x : Y.ker) : p x.val = x := by
    apply Subtype.ext
    change x.val - X (Y x.val) = x.val
    rw [show Y x.val = 0 from x.property, map_zero, sub_zero]
  let A (i : Fin 3) := Y.ker.subtype.comp (f.comp (LinearMap.single K (fun _ => E) i))
  let B (i : Fin 3) := (LinearMap.proj i).comp (g.comp p)
  refine ⟨A,B,?_,?_,?_⟩
  · intro i j
    ext x
    change g (p (f (Pi.single j x)).val) i = _
    rw [hp, ← LinearMap.comp_apply, hg]
    split
    · next e => subst j; simp
    · next e => simp [Pi.single_eq_of_ne e]
  · intro i
    ext x
    exact (f (Pi.single i x)).property
  · intro i
    ext x
    have e : p (X x) = 0 := by
      apply Subtype.ext
      change X x - X (Y (X x)) = 0
      rw [← LinearMap.comp_apply Y, h, LinearMap.id_apply, sub_self]
    change g (p (X x)) i = 0
    rw [e, map_zero]
    rfl

def extend {M : Type} (X : ι → M) (A : ι → Fin 3 → M) : Vertex D → M
  | (j,.inl _) => X (w.src j)
  | (j,.inr i) => A (w.src j) i

theorem extend_rel {M N : Type} (X : ι → M) (A : ι → Fin 3 → M)
    (Y : ι → N) (B : ι → Fin 3 → N) (R : M → N → Prop)
    (old : ∀ i j, j ∈ U i → R (X i) (Y j))
    (local₁ : ∀ i k, R (X i) (B i k))
    (local₂ : ∀ i k, R (A i k) (Y i))
    (local₃ : ∀ i k l, k ≠ l → R (A i k) (B i l)) :
    ∀ x y, y ∈ w.adj x → R (w.extend X A x) (w.extend Y B y) := by
  rintro ⟨d,b|k⟩ ⟨e,f|l⟩ h
  · obtain ⟨_,_,rfl⟩ := (show b = false ∧ f = false ∧ w.rev d = e from h)
    exact old _ _ (w.edge d)
  · change R (X (w.src d)) (B (w.src e) l)
    rcases (show w.link d b e l from h) with rfl|⟨_,rfl,_⟩
    · exact local₁ _ _
    · rw [w.same]; exact local₁ _ _
  · change R (A (w.src d) k) (Y (w.src e))
    rcases (show w.link e f d k from h) with rfl|⟨_,rfl,_⟩
    · exact local₂ _ _
    · rw [w.same]; exact local₂ _ _
  · obtain ⟨rfl,n⟩ := (show d = e ∧ k ≠ l from h)
    exact local₃ _ _ _ n

theorem block_lift [Finite ι] [Finite D] (dim : 4*d ≤ r)
    (fit : BlockFit K U d r) : BlockFit K w.adj d r := by
  obtain ⟨S,h⟩ := blockFit_iff.mp fit
  obtain ⟨P,ranges,idem,kill⟩ := Magic.projections h
  let e (i : ι) : (Fin d → K) ≃ₗ[K] LinearMap.range (P i) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [ranges, h.1]; simp)
  let X (i : ι) := (LinearMap.range (P i)).subtype.comp (e i).toLinearMap
  let Y (i : ι) := (e i).symm.toLinearMap.comp (P i).rangeRestrict
  have diag (i : ι) : (Y i).comp (X i) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (e i).symm ((P i).rangeRestrict (e i x).val) = x
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change P i (e i x).val = (e i x).val
    obtain ⟨v,hv⟩ := (e i x).property
    rw [← hv]
    exact LinearMap.congr_fun (idem i) v
  have off (i j : ι) (a : j ∈ U i) : (Y i).comp (X j) = 0 := by
    apply LinearMap.ext
    intro x
    have q : (P i).rangeRestrict (e j x).val = 0 := by
      apply Subtype.ext
      change P i (e j x).val = 0
      obtain ⟨v,hv⟩ := (e j x).property
      rw [← hv]
      exact LinearMap.congr_fun (kill _ _ a) v
    change (e i).symm ((P i).rangeRestrict (e j x).val) = 0
    rw [q,map_zero]
  choose A B diag' left right using fun i => frame (X i) (Y i) (diag i) (by simpa using dim)
  have eq : finrank K (Fin r → K) = r := by simp
  refine eq ▸ CycleGraph.Data.of_maps w.adj (w.extend X A) (w.extend Y B) ?_ ?_
  · rintro ⟨j,b|k⟩
    · exact diag _
    · exact (diag' _ k k).trans (ite_eq_left rfl)
  · exact w.extend_rel Y B X A (fun y x => y.comp x = 0) off left right
      (fun i k l n => (diag' i k l).trans (ite_eq_right n))

end RankFour.Wiring
