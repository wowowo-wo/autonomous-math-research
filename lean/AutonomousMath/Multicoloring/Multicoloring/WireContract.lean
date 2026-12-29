import Multicoloring.Wiring
import Multicoloring.MagicClique
import Multicoloring.Minrank

/-! Contracting a chain at the clique bound. Equal terminals allow
the three conflicts to the next triangle to be split between them. -/

namespace Multicoloring.Wiring
open Module

variable {ι D : Type} {U : ι → Set ι} (w : Wiring U D)
  {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {d : ℕ}

private def triangle (P : End K V) (L : Fin 3 → End K V) : Magic.Outcome → End K V
  | (false,false) => P
  | (false,true) => L 0
  | (true,false) => L 1
  | (true,true) => L 2

private theorem unique (dim : finrank K V = 4*d)
    (L : Fin 3 → End K V) (rank : ∀ i, finrank K (LinearMap.range (L i)) = d)
    (mul : ∀ i j, L i * L j = if i = j then L i else 0)
    (P Q : End K V)
    (hp : finrank K (LinearMap.range P) = d) (hq : finrank K (LinearMap.range Q) = d)
    (ip : P * P = P) (iq : Q * Q = Q)
    (op : ∀ i, P * L i = 0 ∧ L i * P = 0)
    (oq : ∀ i, Q * L i = 0 ∧ L i * Q = 0) : P = Q := by
  have sat (M : End K V) (hm : finrank K (LinearMap.range M) = d) (im : M*M=M)
      (om : ∀ i, M * L i = 0 ∧ L i * M = 0) :
      M + L 0 + (L 1 + L 2) = 1 := by
    have h : Magic.Partition (triangle M L) := by
      apply Magic.saturate _ dim
      · rintro ⟨_|_,_|_⟩ <;> first | exact hm | exact rank _
      · rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;>
          simp [triangle, im, fun i => (om i).1, fun i => (om i).2, mul]
    simpa [Magic.Outcome, Fintype.sum_prod_type, triangle, add_comm, add_left_comm,
      add_assoc] using h.sum
  exact add_right_cancel (add_right_cancel ((sat P hp ip op).trans (sat Q hq iq oq).symm))

private theorem paired (dim : finrank K V = 4*d)
    (P : Vertex D → End K V) (rank : ∀ z, finrank K (LinearMap.range (P z)) = d)
    (idem : ∀ z, P z * P z = P z)
    (kill : ∀ z z', z' ∈ w.adj z → P z * P z' = 0) :
    ∀ j k, w.src j = w.src k → P (a j false) = P (a k false) := by
  have same (j : D) (z : Vertex D)
      (n : ∀ i, c j i ∈ w.adj z) : P z = P (a j false) := by
    refine unique dim (fun i => P (c j i)) (fun _ => rank _) ?_
      _ _ (rank _) (rank _) (idem _) (idem _) ?_ ?_
    · intro i l
      split
      · next e => subst l; exact idem _
      · next e => exact kill _ _ ⟨rfl,e⟩
    · exact fun i => ⟨kill _ _ (n i),kill _ _ (w.symm (n i))⟩
    · intro i
      have e : c j i ∈ w.adj (a j false) := Or.inl rfl
      exact ⟨kill _ _ e,kill _ _ (w.symm e)⟩
  apply w.propagate (fun j => P (a j false))
  intro j act
  symm
  refine unique dim (fun i => P (c (w.next j) i)) (fun _ => rank _) ?_
    _ _ (rank _) (rank _) (idem _) (idem _) ?_ ?_
  · intro i l
    split
    · next e => subst l; exact idem _
    · next e => exact kill _ _ ⟨rfl,e⟩
  · intro i
    have e : c (w.next j) i ∈ w.adj (a j (side i)) := Or.inr ⟨act,rfl,rfl⟩
    rw [← same j (a j (side i)) (fun _ => Or.inl rfl)]
    exact ⟨kill _ _ e,kill _ _ (w.symm e)⟩
  · intro i
    have e : c (w.next j) i ∈ w.adj (a (w.next j) false) := Or.inl rfl
    exact ⟨kill _ _ e,kill _ _ (w.symm e)⟩

theorem contract (dim : finrank K V = 4*d) {W : Vertex D → Submodule K V}
    (fit : Fits (Single w.adj) d W) :
    ∃ S : ι → Submodule K V, Fits (Single U) d S ∧ ∀ j, S (w.src j) = W (a j false) := by
  obtain ⟨P,ranges,idem,kill⟩ := Magic.projections fit
  have rank (z) : finrank K (LinearMap.range (P z)) = d := by rw [ranges, fit.1]
  have eq := w.paired dim P rank idem kill
  choose r hr using w.onto
  let Q (i : ι) := P (a (r i) false)
  have ident (j : D) : Q (w.src j) = P (a j false) := eq _ _ (hr _)
  refine ⟨fun i => LinearMap.range (Q i), ⟨fun i => rank _, ?_⟩, ?_⟩
  · rintro i T (rfl : T = U i)
    have vanish : (⨆ j ∈ U i, LinearMap.range (Q j)) ≤ LinearMap.ker (Q i) := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      obtain ⟨z,rfl,rfl⟩ := w.covers i j hj
      rw [ident,ident]
      rintro _ ⟨x,rfl⟩
      have e : a (w.rev z) false ∈ w.adj (a z false) := ⟨rfl,rfl,rfl⟩
      exact LinearMap.congr_fun (kill _ _ e) x
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have e : Q i (Q i x) = 0 := vanish hx
    exact (LinearMap.congr_fun (idem _) x).symm.trans e
  · intro j
    simp only [ident, ranges]

theorem block_contract [Finite ι] [Finite D] (fit : BlockFit K w.adj d (4*d)) :
    BlockFit K U d (4*d) := by
  obtain ⟨W,h⟩ := blockFit_iff.mp fit
  obtain ⟨S,g,_⟩ := w.contract (by simp) h
  exact blockFit_iff.mpr ⟨S,g⟩

end Multicoloring.Wiring
