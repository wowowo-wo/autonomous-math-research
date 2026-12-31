import DeckOne.Uniform
import DeckOne.Build
import DeckOne.Matrix
import DeckOne.Sparse
import DeckOne.BoxDense
import Mathlib.Order.Lattice.Nat

/-! Two extremal functions. The stronger observation records multiplicities,
whereas the weaker one permits arbitrary repetitions from a single list. -/

namespace DeckOne
open SimpleGraph
open scoped Classical
noncomputable section

/-- Sizes of compatible families. With multiplicities, each graph must use
the list exactly once via a bijection from its vertices to the cards. -/
def sizes (n d : ℕ) (multiplicities : Bool) : Set ℕ :=
  {K | ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J)
    (G : Fin K → SimpleGraph V) (C : J → RootCard),
    Fintype.card V = n ∧ Fintype.card J ≤ n ∧
    (∀ i, (G i).Connected) ∧ (∀ i x, (G i).degree x ≤ d) ∧
    (∀ i j, Nonempty (G i ≃g G j) → i = j) ∧
    (∀ i x, ∃ j, Fits (G i) x (C j)) ∧
    (multiplicities = true → ∀ i, ∃ e : V ≃ J, ∀ x, Fits (G i) x (C (e x)))}

def maximum (n d : ℕ) (multiplicities : Bool) := sSup (sizes n d multiplicities)
def rank (n d : ℕ) := min (d-2) (n/2/2)
def reference (n d : ℕ) := base (n/2) (rank n d)

variable {n d m r k K : ℕ} {a : Bool}

theorem witness (hn : 6 ≤ n) (hd : 3 ≤ d) (a : Bool) :
    ∃ K ∈ sizes n d a, reference n d ≤ K * (d+1)^(6*n) := by
  let m := n/2
  let r := n%2
  let k := rank n d
  have hm : 0 < m := by unfold m; omega
  have hr : r ≤ 1 := by unfold r; omega
  have eq : 2*m+r = n := by unfold m r; omega
  have hcard : Fintype.card (Build.Vert m r) = n := Build.card_vert.trans eq
  have hk : k ≤ d-2 := min_le_left _ _
  obtain ⟨K,G,C,conn,deg,fit,inj,cnt⟩ := buildLower m k r hm hr
  refine ⟨K,⟨Build.Vert m r,Build.Vert m r,inferInstance,inferInstance,
      G,C,hcard,hcard.le,conn,fun i x => (deg i x).trans (by omega),inj,
      fun i x => ⟨x,fit i x⟩,fun _ i => ⟨Equiv.refl _,fit i⟩⟩,?_⟩
  rw [eq] at cnt
  apply (balanced_lower m k).trans
  apply (Nat.mul_le_mul_right _ cnt).trans
  simp only [mul_assoc]
  apply Nat.mul_le_mul_left
  simpa only [mul_assoc] using
    (lower_overhead hd (by omega : 2*m ≤ n) hk)

theorem distinct {V I : Type} {G : I → SimpleGraph V}
    (no : ∀ i j, Nonempty (G i ≃g G j) → i = j) : Function.Injective G := by
  intro i j e
  apply no
  rw [e]
  exact ⟨Iso.refl⟩

theorem upper_dense (hn : 6 ≤ n) (hd : 3 ≤ d) (h : K ∈ sizes n d a) :
    K ≤ reference n d * n^(300*n*(n.sqrt+1)) := by
  obtain ⟨V,J,f,hj,G,C,hv,sz,_,deg,inj,fit,_⟩ := h
  have bound := list_degree G C (sz.trans hv.ge) fit (distinct inj)
    (hn.trans hv.ge) d deg
  rw [hv,Fintype.card_fin] at bound
  have cmp := choices_dense (m := n/2) (r := n%2) (by omega) (by omega)
    hd (k := rank n d) rfl
  rw [show 2*(n/2)+n%2 = n by omega] at cmp
  apply (bound.trans (Nat.mul_le_mul_left _ cmp)).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (dense_loss (by omega))

end
end DeckOne
