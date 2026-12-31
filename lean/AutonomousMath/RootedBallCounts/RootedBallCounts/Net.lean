import RootedBallCounts.Remote
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

namespace RootedBallCounts
namespace Distances
open Finset

variable {V : Type*} (G : Distances V)

def Sparse (S : Finset V) (t : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t < G.d x y

theorem net (A : Finset V) (t : ℕ) :
    ∃ S ⊆ A, G.Sparse S t ∧ ∀ x ∈ A, ∃ y ∈ S, G.d y x ≤ t := by
  classical
  let F := A.powerset.filter fun S => G.Sparse S t
  obtain ⟨S,hS,hmax⟩ := exists_max_image F card ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Sparse]⟩⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp hS
  rw [mem_powerset] at sub
  refine ⟨S,sub,sep,?_⟩
  intro x hx
  by_contra! bad
  have out : x ∉ S := fun h => by have := bad x h; rw [G.self] at this; omega
  have big : insert x S ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub), ?_⟩
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl | hyS <;> rcases mem_insert.mp hz with rfl | hzS
    · exact False.elim (ne rfl)
    · rw [G.symm]; exact bad z hzS
    · exact bad y hyS
    · exact sep y hyS z hzS ne
  have := hmax _ big
  rw [card_insert_of_notMem out] at this
  omega

variable [Fintype V]

theorem sparse_card (geo : G.Geodesic) {S : Finset V} {t : ℕ} (sep : G.Sparse S t) :
    S.card ≤ 1 ∨ S.card * (t/2+1) ≤ Fintype.card V := by
  classical
  by_cases small : S.card ≤ 1
  · exact .inl small
  right
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (by omega : 1 < S.card)
  have get (x : V) (hx : x ∈ S) (i : ℕ) (hi : i < t/2+1) : ∃ y, G.d x y = i := by
    obtain ⟨z,hz⟩ : ∃ z, t < G.d x z := by
      by_cases e : x = a
      · subst x; exact ⟨_,sep a ha b hb ne⟩
      · exact ⟨_,sep x hx a ha e⟩
    obtain ⟨y,hy,_⟩ := geo x z i (by omega)
    exact ⟨y,hy⟩
  let f (q : V × ℕ) := if h : q.1 ∈ S ∧ q.2 < t/2+1 then
    (get q.1 h.1 q.2 h.2).choose else q.1
  have spec (q : V × ℕ) (hq : q ∈ S ×ˢ range (t/2+1)) :
      G.d q.1 (f q) = q.2 := by
    simp only [mem_product,mem_range] at hq
    rw [show f q = _ from dite_eq_left hq]
    exact (get _ hq.1 _ hq.2).choose_spec
  rw [← card_range (t/2+1), ← card_product, ← card_univ]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro p hp q hq eq
  have h1 := spec p hp
  have h2 := spec q hq
  rw [eq] at h1
  have fst : p.1 = q.1 := by
    by_contra ne'
    have l := sep _ (mem_product.mp hp).1 _ (mem_product.mp hq).1 ne'
    have h := G.tri p.1 (f q) q.1
    rw [G.symm (f q) q.1] at h
    have i := mem_range.mp (mem_product.mp hp).2
    have j := mem_range.mp (mem_product.mp hq).2
    omega
  rw [fst] at h1
  exact Prod.ext fst (h1.symm.trans h2)

def sphere (p : V) (r : ℕ) : Finset V := univ.filter fun y => G.d p y = r

/-- An explicit budget for net and sphere sizes at scale s. -/
def budget (n s : ℕ) := 2000000*n/s+1

theorem sparse_budget (geo : G.Geodesic) {S : Finset V} {s : ℕ} (hs : 0 < s)
    (sep : G.Sparse S (s/1000000)) : S.card ≤ budget (Fintype.card V) s := by
  rcases G.sparse_card geo sep with small | large
  · exact small.trans (Nat.succ_le_succ (Nat.zero_le _))
  have h := Nat.mul_le_mul_left S.card (show s ≤ 2000000 * (s/1000000/2+1) by omega)
  rw [Nat.mul_left_comm] at h
  have hh := h.trans (Nat.mul_le_mul_left 2000000 large)
  exact (Nat.le_div_iff_mul_le hs |>.mpr hh).trans (Nat.le_succ _)

theorem small_sphere (p : V) (s : ℕ) (hs : 10^7 ≤ s) :
    ∃ r, s ≤ 400000*r ∧ 200000*r ≤ s ∧
      (G.sphere p r).card ≤ budget (Fintype.card V) s := by
  let I := Icc (s/400000+1) (s/200000)
  have lb : s ≤ 2000000*I.card := by unfold I; rw [Nat.card_Icc]; omega
  have h := Nat.mul_le_mul_left (budget (Fintype.card V) s) lb
  rw [Nat.mul_left_comm, Nat.mul_comm (budget _ _) I.card] at h
  have pos := (Nat.div_lt_iff_lt_mul (show 0 < s by omega)).mp
    (Nat.lt_succ_self (2000000*Fintype.card V/s))
  have bound : Fintype.card V < I.card * budget (Fintype.card V) s := by
    unfold budget at *
    rw [Nat.succ_eq_add_one] at pos
    omega
  obtain ⟨r,hr,c⟩ := exists_card_fiber_lt_of_card_lt_mul
    (s := univ) (f := G.d p) (by rw [card_univ]; exact bound)
  obtain ⟨lo,hi⟩ := mem_Icc.mp hr
  exact ⟨r, by omega, by omega, le_of_lt c⟩

end Distances
end RootedBallCounts
