import Multicoloring.ArithmeticPath
import Multicoloring.ArithmeticProfile
import Multicoloring.ArithmeticThreshold

/-! Explicit bounded-pathwidth examples for the first attaining width and
the number of indecomposable widths. The path bound is the bag cardinality. -/
namespace Multicoloring.Arithmetic

open Data Arithmetic.Path Kneser

private theorem sum_card_bound {I J : Type} [Finite I] [Finite J] (P : I ⊕ J → Prop) :
    Nat.card {x // P x} ≤ Nat.card {i // P (.inl i)} + Nat.card J := by
  let f : {x // P x} → {i // P (.inl i)} ⊕ J
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr j,_⟩ => .inr j
  have inj : Function.Injective f := by
    rintro ⟨i|j,hi⟩ ⟨k|l,hk⟩ e <;> simp [f] at e ⊢ <;> exact e
  rw [← Nat.card_sum]
  exact Nat.card_le_card_of_injective f inj

theorem threshold_path (h : ℕ) : HasPathDecomposition (threshold h).adj 150 := by
  let a : Fin (h+1) ⊕ Fin 3 → Fin (h+1) := Sum.elim id (fun _ => Fin.last h)
  let b : Fin h ⊕ Bool → Fin (h+1) := Sum.elim Fin.castSucc (fun _ => Fin.last h)
  refine ⟨h,bag a b,fun n => ?_,covered _ _,adjacent _ _ _ ?_,convex _ _⟩
  · apply (bag_card _ _ n).trans
    have u := sum_card_bound (fun i => near n (a i))
    have v := sum_card_bound (fun k => b k = n)
    change Nat.card {i // near n (a i)} ≤ Nat.card {i // near n i} + Nat.card (Fin 3) at u
    change Nat.card {k // b k = n} ≤ Nat.card {k : Fin h // k.castSucc = n} + Nat.card Bool at v
    rw [Nat.card_fin] at u
    rw [show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl] at v
    have := local_size n
    have := gate_size n
    omega
  · rintro (k|(_|_)) i <;> fin_cases i <;> simp [a,b,threshold,near,chain]

theorem exponential_period (h : ℕ) :
    Nat.card (Vertex (Fin (h+1)) (Fin h)) = 12 + 43*h ∧
    HasPathDecomposition (chain h).adj 55 ∧ Profile (chain h).adj 3 (multiples (2^h)) :=
  ⟨chain_order h,chain_path h,(exponential h).2⟩

theorem exponential_atoms (h : ℕ) :
    Nat.card (Vertex (Fin (h+1) ⊕ Fin 3) (Fin h ⊕ Bool)) = 107 + 43*h ∧
    HasPathDecomposition (threshold h).adj 150 ∧
    Profile (threshold h).adj 3 (tailMonoid (2^h)) ∧
    (atoms (tailMonoid (2^h))).ncard = 2^h :=
  ⟨threshold_order h,threshold_path h,(threshold h).profile _
    (fun d => ⟨threshold_exact h d,threshold_round h d⟩),threshold_atom_count h⟩

end Multicoloring.Arithmetic
