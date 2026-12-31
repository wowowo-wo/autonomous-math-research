import RootedBallCounts.LowerOrbit
import RootedBallCounts.LowerMultiplicity
import RootedBallCounts.LowerPadded

/-! A self-contained finite bound. No counting assumption about
regular graphs or high-girth graphs is needed. -/

namespace RootedBallCounts
open Core Core.Reflection
open scoped Classical

/-- Fix the depth t of the colored base construction. For every number of
sheets m, odd subdivision length 2h+3, and order n in the stated range,
the construction produces K distinct subcubic graphs with a common deck. -/
theorem lifted_families (t : ℕ) :
    ∃ B d : ℕ, 3 ≤ B ∧ B ≤ (4^(t+1)+1)^9 ∧ B ≤ 4*d ∧
      ∀ m h n R : ℕ, 1 ≤ m → 2*R+1 ≤ span h*t → B*m*(3*(h+1)+1) ≤ n →
        ∃ K : ℕ, SubcubicFamily n R K ∧
          m.factorial^d ≤ K*((B*m)*27^(B*m)) := by
  let N := 4^(t+1)+1
  have : NeZero N := ⟨Nat.succ_ne_zero _⟩
  have ht : 1 ≤ t+1 := Nat.succ_pos _
  have hn : 4^(t+1) < N := Nat.lt_succ_self _
  let P := Reflection.graph ht hn
  obtain ⟨F⟩ := Frame.exists_frame (graph_joined ht hn) (origin N)
  obtain ⟨s⟩ := F.index_exists
  refine ⟨Fintype.card (Point N),Fintype.card (F.Other s),F.three,
    order_le,by simpa only [← Nat.card_eq_fintype_card] using F.other_bound s,?_⟩
  intro m h n R hm hr hsize
  have : NeZero m := ⟨by omega⟩
  have : Nonempty (Point N) := ⟨origin N⟩
  obtain ⟨K,codes,hi,hc⟩ := Frame.many s m
  refine ⟨K,?_,by simpa only [← Nat.card_eq_fintype_card] using hc⟩
  exact padded_family (fun i => Frame.cover (codes i))
    (fun _ => Frame.cover_joined _) (fun _ => Frame.cover_free (graph_free ht hn) _)
    hi hr (by rw [Fintype.card_prod,Fintype.card_fin]; exact hsize)

end RootedBallCounts
