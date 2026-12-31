import RootedBallCounts.SheetDeck
import Mathlib.Data.Fintype.Perm

namespace RootedBallCounts
namespace Lifts
open SimpleGraph Graphs Finset
noncomputable section
open scoped Classical

variable {V U X : Type} {G : SimpleGraph V} {R : ℕ}

theorem graph_injective (U : Type) (p : V) : Function.Injective (double (G := G) U p) := by
  intro σ τ eq
  funext e
  obtain ⟨e,h⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have a : (double U p σ).Adj (.inl (x,false)) (.inl (y,σ ⟨s(x,y),h⟩)) :=
      ⟨h,by simp [label,h]⟩
    rw [eq] at a
    have b : label τ x y = (false ^^ σ ⟨s(x,y),h⟩) := a.2
    simpa [label,h] using b.symm

theorem select [Fintype V] [Fintype X] (E : X → SimpleGraph V)
    (inj : Function.Injective E) :
    ∃ A : Finset X, Fintype.card X ≤ A.card * Nat.factorial (Fintype.card V) ∧
      ∀ i ∈ A, ∀ j ∈ A, Nonempty (E i ≃g E j) → i = j := by
  let P (T : Finset X) := ∀ i ∈ T, ∀ j ∈ T, Nonempty (E i ≃g E j) → i = j
  obtain ⟨A,h,hmax⟩ := exists_max_image (univ.filter P) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [P]⟩⟩
  have distinct := (mem_filter.mp h).2
  have covers (i : X) : ∃ j : A, Nonempty (E i ≃g E j) := by
    by_contra bad
    have none (j : A) (h : Nonempty (E i ≃g E j)) := bad ⟨j,h⟩
    have out : i ∉ A := fun hi => none ⟨i,hi⟩ ⟨Iso.refl⟩
    have ext : P (insert i A) := by
      intro j hj k hk iso
      rcases mem_insert.mp hj with rfl | mj <;> rcases mem_insert.mp hk with rfl | mk
      · rfl
      · exact False.elim (none ⟨k,mk⟩ iso)
      · exact False.elim (none ⟨j,mj⟩ (iso.map fun e => e.symm))
      · exact distinct j mj k mk iso
    have le := hmax _ (mem_filter.mpr ⟨mem_univ _,ext⟩)
    rw [card_insert_of_notMem out] at le
    omega
  choose j hj using covers
  let f (i : X) := Classical.choice (hj i)
  let code (i : X) : A × Equiv.Perm V := (j i,(f i).toEquiv)
  have encode : Function.Injective code := by
    intro i k eq
    apply inj
    ext x y
    have e : j i = j k := congrArg Prod.fst eq
    have r (v : V) : f i v = f k v := DFunLike.congr_fun
      (show (f i).toEquiv = (f k).toEquiv from congrArg Prod.snd eq) v
    rw [← (f i).map_adj_iff, ← (f k).map_adj_iff, r, r, e]
  have est := Fintype.card_le_of_injective code encode
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_coe] at est
  exact ⟨A,est,distinct⟩

/-- Arbitrary padding by at least one vertex, with one deck and many types.
The input need not be regular. -/
theorem lift_count [Fintype V] [Fintype U] [Nonempty U]
    (conn : G.Connected) (long : LongCycles G R) (p : V) :
    ∃ A : Finset (Signing G),
      2 ^ Fintype.card G.edgeSet ≤ A.card * Nat.factorial (2*Fintype.card V + Fintype.card U) ∧
      (∀ i ∈ A, (double U p i).Connected) ∧
      (∀ i ∈ A, ∀ j ∈ A, SameDeck R (double U p i) (double U p j)) ∧
      (∀ i ∈ A, ∀ j ∈ A, Nonempty (double U p i ≃g double U p j) → i = j) := by
  obtain ⟨A,h,dist⟩ := select (double (G := G) U p) (graph_injective U p)
  refine ⟨A,?_,fun i _ => connected conn p i,fun i _ j _ => common_deck conn long p i j,dist⟩
  simpa only [Signing,Fintype.card_fun,Fintype.card_bool,Space,Fintype.card_sum,
    Fintype.card_prod,mul_comm (Fintype.card V) 2] using h

end
end Lifts
end RootedBallCounts
