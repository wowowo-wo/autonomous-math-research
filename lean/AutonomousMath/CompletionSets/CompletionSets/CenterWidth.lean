import CompletionSets.Center
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-! # Sharp bounds in terms of the width

For a finite ground set, the path inequalities need only be tested on
walks with fewer edges than vertices. Among walks no heavier than a
given one, minimize the number of edges to obtain this bound.
-/

namespace CompletionSets
noncomputable section
open scoped Classical
open Finset
variable {X : Type*} {L U : Table X} {A : ℝ}

namespace Center

structure ExactWidth (L U : Table X) (A : ℝ) : Prop extends Width L U A where
  tight : ∃ x y, U x y = L x y + A

variable {x y : X} {k : ℕ} {a : ℝ}

/-- In a minimum-edge walk each suffix starts at a different vertex. -/
private theorem Walk.vertices (w : Walk L x y k a) (B : Sharp L U)
    (best : ∀ {j b}, Walk L x y j b → b ≤ a → k ≤ j) :
    ∃ S : Finset X, S.card = k+1 ∧
      ∀ v ∈ S, ∃ j ≤ k, ∃ b ≤ a, Walk L v y j b := by
  induction w with
  | nil x =>
    refine ⟨{x},card_singleton _,?_⟩
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨0,le_rfl,0,le_rfl,.nil _⟩
  | @cons x y z k a w ih =>
    have tail : ∀ {j b}, Walk L y z j b → b ≤ a → k ≤ j := by
      intro j b u h
      exact Nat.le_of_succ_le_succ (best (.cons x u) (add_le_add_right h _))
    obtain ⟨S,sz,ends⟩ := ih tail
    have fresh : x ∉ S := by
      intro hx
      obtain ⟨j,hj,b,hb,u⟩ := ends x hx
      exact (Nat.not_succ_le_self k) ((best u
        (hb.trans (le_add_of_nonneg_left (B.nonneg x y)))).trans hj)
    refine ⟨insert x S,by rw [card_insert_of_notMem fresh,sz],?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact ⟨_,le_rfl,_,le_rfl,.cons _ w⟩
    obtain ⟨j,hj,b,hb,u⟩ := ends v h
    exact ⟨j,hj.trans (Nat.le_succ _),b,hb.trans (le_add_of_nonneg_left (B.nonneg _ _)),u⟩

theorem Walk.shorten [Fintype X] (w : Walk L x y k a) (B : Sharp L U) :
    ∃ j ≤ k, j+1 ≤ Fintype.card X ∧ ∃ b ≤ a, Walk L x y j b := by
  have ex : ∃ j, ∃ b ≤ a, Walk L x y j b := ⟨k,a,le_rfl,w⟩
  obtain ⟨b,hb,u⟩ := Nat.find_spec ex
  have best : ∀ {i c}, Walk L x y i c → c ≤ b → Nat.find ex ≤ i :=
    fun u h => Nat.find_min' ex ⟨_,h.trans hb,u⟩
  obtain ⟨S,sz,_⟩ := u.vertices B best
  exact ⟨Nat.find ex,Nat.find_min' ex ⟨a,le_rfl,w⟩,sz.ge.trans (card_le_univ S),b,hb,u⟩

theorem ExactWidth.lower (h : ExactWidth L U A) (B : Sharp L U) :
    A/2 ≤ radius L U := by
  obtain ⟨x,y,e⟩ := h.tight
  linarith only [e,(h.toWidth.optimal B).width.bound x y]

theorem Width.finite [Fintype X] (h : Width L U A) (B : Sharp L U)
    (hn : 1 ≤ Fintype.card X) :
    Test L U (((Fintype.card X:ℝ)-1)*A/(Fintype.card X:ℝ)) := by
  let N : ℝ := Fintype.card X
  let r := (N-1)*A/N
  have one : 1 ≤ N := by unfold N; exact_mod_cast hn
  have pos := zero_lt_one.trans_le one
  have nn : 0 ≤ r := div_nonneg (mul_nonneg (sub_nonneg.mpr one) h.nonneg) pos.le
  have small : r ≤ A := (div_le_iff₀ pos).mpr (by linarith only [h.nonneg])
  have fixed : N*r = (N-1)*A := mul_div_cancel₀ _ pos.ne'
  refine ⟨nn,?_⟩
  intro x y k a w
  obtain ⟨j,hj,short,b,hb,u⟩ := w.shorten B
  have step : (j:ℝ)+1 ≤ N := by unfold N; exact_mod_cast short
  have gap := mul_le_mul_of_nonneg_right step (sub_nonneg.mpr small)
  have aux := u.bound B.top.1.toPseudo h.bound
  have count : (j:ℝ) ≤ k := by exact_mod_cast hj
  change U x y ≤ a + ((k:ℝ)+1)*r
  linarith only [aux,gap,hb,fixed,mul_le_mul_of_nonneg_right count nn]

end Center

open Center

theorem Sharp.exactWidth [Fintype X] [Nonempty X] (B : Sharp L U) :
    ∃ A, ExactWidth L U A := by
  obtain ⟨⟨x,y⟩,_,best⟩ := univ.exists_max_image
    (fun p : X × X => U p.1 p.2 - L p.1 p.2) univ_nonempty
  refine ⟨U x y - L x y,⟨sub_nonneg.mpr (B.top.2 x y).1,?_⟩,x,y,?_⟩
  · exact fun i j => sub_le_iff_le_add'.mp (best (i,j) (mem_univ _))
  exact (add_sub_cancel _ _).symm

theorem Sharp.width_bounds [Fintype X] (B : Sharp L U) (h : ExactWidth L U A)
    (hn : 1 ≤ Fintype.card X) :
    A/2 ≤ radius L U ∧ radius L U ≤ ((Fintype.card X:ℝ)-1)*A/(Fintype.card X:ℝ) :=
  ⟨h.lower B,(h.toWidth.finite B hn).radius_le⟩

end
end CompletionSets
