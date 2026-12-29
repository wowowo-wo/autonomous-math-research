import Multicoloring.Wiring
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Ordering repeated incidences. The Boolean copy ensures that even
a vertex of degree one has two distinct incidence positions. -/

namespace Multicoloring.Wiring

private theorem rotate_move {n : ℕ} (h : 1 < n) (x : Fin n) : finRotate n x ≠ x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro e
  have c := coe_finRotate x
  rw [e] at c
  split at c
  · next last => rw [last,Fin.val_last] at c; omega
  · omega

private theorem constant {M : Type} {n : ℕ} (f : Fin n → M)
    (step : ∀ i, i < finRotate _ i → f (finRotate _ i) = f i) (i j : Fin n) :
    f i = f j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.neZero.out
  have same (x : Fin (m+1)) : f x = f 0 := by
    induction x using Fin.induction with
    | zero => rfl
    | succ y ih =>
      have h : finRotate (m+1) y.castSucc = y.succ := finRotate_of_lt y.isLt
      have a := step y.castSucc (by rw [h]; exact Fin.castSucc_lt_succ)
      exact (h ▸ a).trans ih
  exact (same i).trans (same j).symm

variable {ι : Type} {U : ι → Set ι}

abbrev Dart (U : ι → Set ι) := Σ i, (↥(U i) × Bool)

def rotate (n : ι → ℕ) (e : ∀ i, (↥(U i) × Bool) ≃ Fin (n i)) :
    Equiv.Perm (Dart U) :=
  Equiv.Perm.sigmaCongrRight fun i => ((e i).trans (finRotate (n i))).trans (e i).symm

def ordered (sym : ∀ i j, j ∈ U i → i ∈ U j) (irr : ∀ i, i ∉ U i)
    (ne : ∀ i, (U i).Nonempty)
    (n : ι → ℕ) (large : ∀ i, 1 < n i)
    (e : ∀ i, (↥(U i) × Bool) ≃ Fin (n i)) (wrap : Prop) :
    Wiring U (Dart U) where
  src d := d.1
  onto i := by
    obtain ⟨j,h⟩ := ne i
    exact ⟨⟨i,⟨j,h⟩,false⟩,rfl⟩
  rev d := ⟨d.2.1.val, ⟨d.1,sym _ _ d.2.1.property⟩,d.2.2⟩
  flip := fun _ => rfl
  edge d := d.2.1.property
  diff d h := by
    have he : d.2.1.val = d.1 := congrArg Sigma.fst h
    have hm := d.2.1.property
    rw [he] at hm
    exact irr _ hm
  covers i j h := ⟨⟨i,⟨j,h⟩,false⟩,rfl,rfl⟩
  next := rotate n e
  same := fun _ => rfl
  move := by
    rintro ⟨i,t⟩ h
    have he : (e i).symm (finRotate _ (e i t)) = t := eq_of_heq (Sigma.mk.inj h).2
    exact rotate_move (large i) (e i t) (by simpa using congrArg (e i) he)
  active d := wrap ∨ e d.1 d.2 < finRotate _ (e d.1 d.2)
  propagate := by
    rintro M f h ⟨i,t⟩ ⟨j,u⟩ (eq : i = j)
    subst j
    let F (k : Fin (n i)) := f ⟨i,(e i).symm k⟩
    have step (k) (lt : k < finRotate _ k) : F (finRotate _ k) = F k := by
      have s := h ⟨i,(e i).symm k⟩ (Or.inr (by simpa using lt))
      change f ⟨i,(e i).symm (finRotate _ (e i ((e i).symm k)))⟩ = _ at s
      rw [Equiv.apply_symm_apply] at s
      exact s
    simpa [F] using constant F step (e i t) (e i u)

/-- Closed incidence lists. The order is immaterial for the rank tests.
Use ordered with wrap = False for a linear list without the final link. -/
theorem exists_regular [Finite ι] (sym : ∀ i j, j ∈ U i → i ∈ U j)
    (irr : ∀ i, i ∉ U i) (ne : ∀ i, (U i).Nonempty) :
    ∃ w : Wiring U (Dart U), ∀ d, w.active d := by
  let n (i : ι) := Nat.card (↥(U i) × Bool)
  have large (i : ι) : 1 < n i := by
    let := Fintype.ofFinite (↥(U i) × Bool)
    rw [show n i = Fintype.card (↥(U i) × Bool) from Nat.card_eq_fintype_card]
    obtain ⟨j,hj⟩ := ne i
    exact Fintype.one_lt_card_iff_nontrivial.mpr
      ⟨(⟨j,hj⟩,true),(⟨j,hj⟩,false),by simp⟩
  exact ⟨ordered sym irr ne n large (fun _ => Finite.equivFin _) True,fun _ => Or.inl trivial⟩

end Multicoloring.Wiring
