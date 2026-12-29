import LevelTrees.Board
import LevelTrees.ClosureMap

/-! # Changes in costs, labels, and observed spanning trees -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section
variable {V E U J : Type} [Fintype J] {H D : ℝ} {B h : ℕ}
  (N : Net V E) (e : E) (A : Device U J H D B h)

namespace Board
variable [Fintype E] (P : Board V E)
variable (he : P.N.w e = H) (ha : e ∈ P.act)

def hits (t : ℝ) := P.act.filter (fun i => P.N.w i = t)

theorem mem_hits {i : E} {t : ℝ} :
    i ∈ P.hits t ↔ i ∈ P.act ∧ P.N.w i = t := mem_filter

theorem step_lower : (P.step e A he ha).lower = P.lower + (B : ℝ)*D := by
  change ∑ i ∈ spliceSet e P.marks (A.direct ∪ A.act), (P.N.splice e A he).w i = _
  rw [charge _ _ _ he P.marks (P.inc ha), A.both_charge, lower]
  ring

theorem step_upper : (P.step e A he ha).upper ≤ P.upper + (h:ℝ)*D := by
  change bill (P.receipts e A) + ∑ i ∈ spliceSet e P.act A.act, (P.N.splice e A he).w i ≤ _
  rw [charge _ _ _ he P.act ha,A.active_charge,receipts,bill_add,bill_map,bill_map,upper]
  linarith only [A.bound]

theorem step_count :
    (P.step e A he ha).act.card + 1 = P.act.card + B := by
  change (spliceSet e P.act A.act).card + 1 = _
  rw [count_set, A.many,add_right_comm,card_erase_add_one ha]

theorem step_hits (hlt : D < H) :
    ((P.step e A he ha).hits H).card + 1 = (P.hits H).card := by
  have h : (P.step e A he ha).hits H = spliceSet e (P.hits H) ∅ := by
    ext i
    cases i with
    | inl i =>
      rw [mem_hits,left_set,mem_hits]
      exact and_congr (left_set (e := e) (T := A.act)) Iff.rfl
    | inr j =>
      rw [mem_hits, right_set]
      change (Sum.inr j ∈ spliceSet e P.act A.act ∧ A.N.w j = H) ↔ j ∈ ∅
      rw [right_set,iff_false_intro (notMem_empty j)]
      exact iff_false_intro fun h => hlt.ne (((A.active j h.1).1).symm.trans h.2)
  rw [h,count_set,card_empty,add_zero,card_erase_add_one (P.mem_hits.mpr ⟨ha,he⟩)]

theorem step_labels (x : V) : (P.step e A he ha).label (.inl x) = P.label x :=
  P.N.full_old e A he _ _

theorem step_new (x : U) : (P.step e A he ha).label (.inr x) = D :=
  (P.fresh e A he x).1

variable [Fintype V]

def seen (a : ℝ) := ∀ t, a < t → Same P.N.cheap P.N.full (Upper.level P.label t)

theorem all_seen {a : ℝ} (obs : P.seen a) (minimum : ∀ x, a ≤ P.label x) : P.seen 0 := by
  intro t _
  rcases lt_or_ge a t with h|h
  · exact obs t h
  · have eq : Upper.level P.label t = univ := by
      ext x
      simp [Upper.level,h.trans (minimum x)]
    rw [eq]
    exact P.N.same

variable [Fintype U]

theorem step_seen (obs : P.seen D) : (P.step e A he ha).seen D := by
  intro t ht
  have eq : Upper.level (P.step e A he ha).label t =
      (Upper.level P.label t).image (.inl : V → V ⊕ U) := by
    ext x
    rcases x with x|x
    · simp [Upper.level,P.step_labels e A he ha]
    · simp [Upper.level,P.step_new e A he ha,ht.not_ge]
  rw [eq]
  exact (obs t ht).map Sum.inl Sum.inl_injective
    (P.N.cheap_old e A he) (P.N.full_old e A he)

end Board

end
end LevelTrees
