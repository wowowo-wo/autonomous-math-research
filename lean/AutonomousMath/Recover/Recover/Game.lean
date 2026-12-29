import Recover.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Adaptive query strategies

A derivation is a well-founded decision tree. Its budget bounds expected
cost separately on each input in the current set. Randomization is a
finite mixture chosen before seeing the next answer.
-/
namespace Recover
open Finset
variable {X : Type}

abbrev Domain (X : Type) := Set (Table X)
abbrev Bill (X : Type) := Table X → ℝ
abbrev Goal (X : Type) := Domain X → Prop

def ask (S : Domain X) (x y : X) (d : Table X) : Domain X :=
  {e ∈ S | e x y = d x y}

def readSet (S : Domain X) (U : Finset (X × X)) (d : Table X) : Domain X :=
  {e ∈ S | ∀ p ∈ U, e p.1 p.2 = d p.1 p.2}

inductive Plan (P : Goal X) : Domain X → Bill X → Prop
  | empty {S : Domain X} {b : Bill X} (h : ¬ S.Nonempty) : Plan P S b
  | done {S b} (h : P S) (cost : ∀ d ∈ S, 0 ≤ b d) : Plan P S b
  | query {S b} (x y : X) (go : ∀ d ∈ S, Plan P (ask S x y d) (fun e => b e - 1)) :
      Plan P S b
  | coin {S b} (p : ℝ) (pos : 0 ≤ p) (le : p ≤ 1) {a c : Bill X}
      (l : Plan P S a) (r : Plan P S c)
      (avg : ∀ d ∈ S, p * a d + (1-p) * c d ≤ b d) : Plan P S b
  | uniform {S b} {I : Type} (s : Finset I) (ne : s.Nonempty)
      (a : I → Bill X) (go : ∀ i ∈ s, Plan P S (a i))
      (avg : ∀ d ∈ S, ∑ i ∈ s, a i d ≤ s.card * b d) : Plan P S b
  | mono {S} {a b : Bill X} (p : Plan P S a) (le : ∀ d ∈ S, a d ≤ b d) :
      Plan P S b

variable {P : Goal X} {S T : Domain X} {U : Finset (X × X)} {d : Table X} {x y : X}

theorem mem_ask (hd : d ∈ S) : d ∈ ask S x y d := ⟨hd,rfl⟩
theorem ask_sub : ask S x y d ⊆ S := fun _ h => h.1
theorem known_ask : Known (ask S x y d) x y := fun _ h _ g => h.2.trans g.2.symm
theorem mem_read (hd : d ∈ S) : d ∈ readSet S U d := ⟨hd,fun _ _ => rfl⟩
theorem read_sub : readSet S U d ⊆ S := fun _ h => h.1
theorem known_read (p : X × X) (hp : p ∈ U) :
    Known (readSet S U d) p.1 p.2 := fun _ h _ g => (h.2 p hp).trans (g.2 p hp).symm

theorem Known.mono (h : Known S x y) (sub : T ⊆ S) : Known T x y :=
  fun _ a _ b => h _ (sub a) _ (sub b)
theorem Full.mono (h : Full S x) (sub : T ⊆ S) : Full T x := fun y => (h y).mono sub
theorem AllMetric.mono (h : AllMetric S) (sub : T ⊆ S) : AllMetric T :=
  fun _ a => h _ (sub a)
theorem Known.rev (h : Known S x y) (m : AllMetric S) : Known S y x := by
  intro d hd e he
  rw [(m _ hd).symm y x, (m _ he).symm y x, h _ hd _ he]

theorem Plan.batch {b : Bill X} (U : Finset (X × X))
    (go : ∀ d ∈ S, Plan P (readSet S U d) (fun e => b e - U.card)) : Plan P S b := by
  classical
  induction U using Finset.induction_on generalizing S b with
  | empty =>
    by_cases h : S.Nonempty
    · obtain ⟨d, hd⟩ := h
      simpa [readSet] using go d hd
    · exact .empty h
  | @insert p s np ih =>
    refine .query p.1 p.2 (fun d hd => ih ?_)
    intro e he
    have eq : readSet (ask S p.1 p.2 d) s e = readSet S (insert p s) e := by
      ext f
      simp [readSet,ask, he.2, and_assoc]
    rw [eq]
    simpa [card_insert_of_notMem np, sub_sub, add_comm] using go e he.1

open scoped Classical

variable [Fintype X]

noncomputable def unknown (S : Domain X) : ℕ :=
  (univ.filter (fun p : X × X => ¬Known S p.1 p.2)).card

theorem unknown_le (sub : T ⊆ S) : unknown T ≤ unknown S :=
  card_le_card <| fun _ hp => mem_filter.mpr
    ⟨mem_univ _, fun h => (mem_filter.mp hp).2 (h.mono sub)⟩

theorem unknown_lt (sub : T ⊆ S) (h : ¬Known S x y) (ht : Known T x y) :
    unknown T < unknown S := by
  apply card_lt_card
  constructor
  · exact fun _ hp => mem_filter.mpr ⟨mem_univ _, fun k => (mem_filter.mp hp).2 (k.mono sub)⟩
  · intro he
    exact (mem_filter.mp (he (x := (x,y)) (mem_filter.mpr ⟨mem_univ _,h⟩))).2 ht

end Recover
