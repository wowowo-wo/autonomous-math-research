import Hierarchy.Budget
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A call with fixed reference rows

Allow 12q of the budget for previous rounds. A critical component
continues at twice the price scale. All other components restart with
their own rows. A finite counter bounds the number of doublings even
when the cut is empty.
-/
namespace Hierarchy
variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] {G : SimpleGraph V}
  {c : V → ℝ} {w : ι → ℝ} {r : ι → V → ℕ} {N W : Finset V} {q : ℝ}

theorem scale_induction (hc : ∀ x, 0 < c x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (restart : ∀ U ⊆ N, U.card < N.card → U.Nonempty → Together G U →
      GoodOrder G U c (fun x => 200 * meanCost G c w r U x))
    (sw : W ⊆ N) (ne : W.Nonempty) (hq : 0 < q)
    (bound : ∀ x ∈ W, 3*q/8 ≤ meanCost G c w r N x)
    (inv : Separated c w (fun i => hubs G N (r i)) W q)
    (k : ℕ) (fuel : price c N < ((k:ℝ)+1)*(3*q/8)) :
    GoodOrder G W c (fun x => 200 * meanCost G c w r N x - 12*q) := by
  induction k generalizing W q with
  | zero =>
    obtain ⟨x,hx⟩ := ne
    rw [Nat.cast_zero] at fuel
    linarith only [bound x hx,meanCost_le hc hw hw1 r G N x,fuel]
  | succ k ih =>
    have row (i : ι) (T : Finset V) (tw : T ⊆ W) (a : T.Nonempty) (j : Together G T) :=
      j.shared a (tw.trans sw) (r i)
    obtain ⟨S,hS,bS,step⟩ := scale_step hc hq hw hw1 inv row
    apply delete_order hc hS
    · intro x hx
      linarith only [bound x (hS hx),hq,bS]
    intro U piece
    have un : U ⊆ N := (piece.sub.trans Finset.sdiff_subset).trans sw
    by_cases light : LightLoss c w (fun i => hubs G N (r i)) q U
    · obtain ⟨low,new,hb⟩ := step U piece light
      have bu (x) (hx : x ∈ U) : 3*(2*q)/8 ≤ meanCost G c w r N x := by
        have a := hb x hx
        rw [loss_empty] at a
        linarith only [a]
      have f : price c N < ((k:ℝ)+1)*(3*(2*q)/8) := by
        rw [Nat.cast_succ] at fuel
        nlinarith only [fuel, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hq.le]
      apply (ih un piece.ne (by linarith) bu new f).relax
      intro x _
      linarith only [low]
    have lost : ∀ x ∈ U, q/8 ≤ loss c w (fun i => hubs G N (r i)) x U :=
      fun x hx => le_of_not_gt fun h => light ⟨x,hx,h⟩
    have strict : U.card < N.card := by
      refine Finset.card_lt_card ⟨un,fun nu => ?_⟩
      obtain ⟨x,hx⟩ := piece.ne
      have bad := lost x hx
      rw [Finset.Subset.antisymm un nu,loss_whole] at bad
      linarith only [hq,bad]
    apply (restart U un strict piece.ne piece.joined).relax
    intro x hx
    linarith only [bS,lost x hx,drop hc hw r G un x]

end Hierarchy
