import MergeRanks.Lengths
import MergeRanks.Floyd

/-!
# Recovery from the entries of a numerical table

The formula uses only the table, its index sets and a list of the labels
in any order. The guarantee is for every metric giving that table.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : V → V → Prop}
  {S W C E T : Finset V} {f g : V → V} {x y z : V} {k u v : ℕ} {U : Finset ℕ}


theorem decode (hu : ∀ i ∈ U, 1 ≤ i ∧ i < k)
    (hk : 3 ≤ k) (he : Enough (Fintype.card V) k U)
    (R : Finset V → ℕ → ℝ) (L : List V) (all : ∀ x, x ∈ L)
    (d : V → V → ℝ) (hd : IsMetric d)
    (hr : ∀ S : Finset V, S.card = k → ∀ i ∈ U, R S i = mergeTime d S i) :
    IsMetric (recover (price R k U) L) ∧ ∀ x y,
      d x y ≤ Real.sqrt 2 * recover (price R k U) L x y ∧
      recover (price R k U) L x y ≤ Real.sqrt 2 * d x y := by
  apply recover_spec hd _ (price_bounds hd hu hk he hr) L all
  intro x y
  by_cases n : x = y
  · rw [n]
  have eq : eligible R k U x y = eligible R k U y x := by
    ext t
    rw [eligible_iff hd hu he.2.2.1 hr,eligible_iff hd hu he.2.2.1 hr]
    exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨Keep.swap,Keep.swap⟩))
  simp only [price,eq,ite_eq_right n,ite_eq_right (Ne.symm n)]

end MergeRanks
