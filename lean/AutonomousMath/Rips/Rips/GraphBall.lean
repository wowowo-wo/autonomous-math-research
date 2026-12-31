import Rips.Routes
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Rips.Lower
open Classical Finset
noncomputable section
variable {X A : Type} [Fintype X] [AddCommGroup A]

def adj (G : Graph X A) (x : X) := univ.filter fun y => ∃ a, G x y a
def deg (G : Graph X A) (x : X) := (adj G x).card
def near (G : Graph X A) (g : ℕ) (x : X) := univ.filter fun y => ¬ Far G g x y

theorem near_bound (G : Graph X A) (D : ℕ) (hd : ∀ x, deg G x ≤ D) (g : ℕ) (x : X) :
    (near G g x).card ≤ (D+1)^g := by
  induction g generalizing x with
  | zero =>
    have sub : near G 0 x ⊆ {x} := by
      intro y hy
      by_contra e
      apply (mem_filter.mp hy).2
      intro n a h
      cases h with
      | nil => exact False.elim (e (mem_singleton_self _))
      | cons => exact Nat.succ_pos _
    simpa using card_le_card sub
  | succ g ih =>
    have sub : near G (g+1) x ⊆ (insert x (adj G x)).biUnion (near G g) := by
      intro y hy
      by_contra e
      apply (mem_filter.mp hy).2
      intro n a h
      cases h with
      | nil =>
        exact False.elim (e (mem_biUnion.mpr ⟨_,mem_insert_self _ _,mem_filter.mpr
          ⟨mem_univ _,fun f => (Nat.not_lt_zero _) (f (.nil _))⟩⟩))
      | @cons x z y a b n edge path =>
        apply Nat.succ_lt_succ
        by_contra h
        exact e (mem_biUnion.mpr ⟨z,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,a,edge⟩),
          mem_filter.mpr ⟨mem_univ _,fun f => h (f path)⟩⟩)
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    refine (sum_le_sum fun y _ => ih y).trans ?_
    rw [sum_const,smul_eq_mul,pow_succ']
    exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.succ_le_succ (hd x)))

theorem find_pair (G : Graph X A) (D g : ℕ) (p : 0 < D)
    (hd : ∀ x, deg G x ≤ D) (hs : 2 * (∑ x, deg G x) ≤ Fintype.card X * D)
    (small : 2*(D+1)^g < Fintype.card X) :
    ∃ u v, deg G u < D ∧ deg G v < D ∧ Far G g u v := by
  let L := univ.filter fun x => deg G x < D
  have b : (D+1)^g < L.card := by
    have h : Fintype.card X * D ≤ L.card * D + ∑ x, deg G x := by
      have pt (x : X) : D ≤ (if deg G x < D then D else 0) + deg G x := by split <;> omega
      have t := sum_le_sum (s := univ) fun x _ => pt x
      rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at t
      exact t
    by_contra! e
    have v : 2 * L.card < Fintype.card X := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_right v p]
  obtain ⟨u,hu⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b)
  obtain ⟨v,hv,e⟩ := not_subset.mp (show ¬ L ⊆ near G g u from
    fun sub => b.not_ge ((card_le_card sub).trans (near_bound G D hd g u)))
  exact ⟨u,v,(mem_filter.mp hu).2,(mem_filter.mp hv).2,
    Classical.byContradiction fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end
end Rips.Lower
