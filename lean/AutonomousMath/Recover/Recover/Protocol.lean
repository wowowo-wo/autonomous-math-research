import Recover.Game

/-! # An explicit query tree with certificates

The input domain may be uncountable. A node asking for a distance
has one child for each real answer. All random choices have finite
support. Every branch ends, even for an impossible transcript.
-/
namespace Recover
open Finset
open scoped Classical
noncomputable section

inductive Protocol (X : Type) : Type 1 where
  | output (d : Table X)
  | query (x y : X) (next : ℝ → Protocol X)
  | coin (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) (l m : Protocol X)
  | draw {I : Type} (s : Finset I) (ne : s.Nonempty) (next : I → Protocol X)

namespace Protocol
variable {X : Type}

def expected : Protocol X → Table X → ℝ
  | .output _, _ => 0
  | .query x y next, d => expected (next (d x y)) d + 1
  | .coin r _ _ l m, d => r * expected l d + (1-r) * expected m d
  | .draw s _ next, d => (∑ i ∈ s, expected (next i) d) / s.card

/-- Every possible return value is the original table and its
transcript certifies the answer among all metrics. No measurement
asks for a diagonal or repeats a pair in either order. -/
def valid : Protocol X → Table X → Finset (X × X) → Prop
  | .output a, d, F => a = d ∧ Cert d F
  | .query x y next, d, F =>
      x ≠ y ∧ (x,y) ∉ F ∧ (y,x) ∉ F ∧ valid (next (d x y)) d (insert (x,y) F)
  | .coin _ _ _ l m, d, F => valid l d F ∧ valid m d F
  | .draw s _ next, d, F => ∀ i ∈ s, valid (next i) d F

def Runs (p : Protocol X) (S : Domain X) (b : Bill X) (F : Finset (X × X)) :=
  ∀ d ∈ S, p.valid d F ∧ p.expected d ≤ b d

structure Transcript (S : Domain X) (F : Finset (X × X)) : Prop where
  met : AllMetric S
  fixed : ∀ q ∈ F, Known S q.1 q.2
  entire : ∀ d ∈ S, ∀ e, Metric e → (∀ q ∈ F, e q.1 q.2 = d q.1 q.2) → e ∈ S

variable {S : Domain X} {F : Finset (X × X)} {x y : X}

theorem Transcript.step (t : Transcript S F) (a : Table X) :
    Transcript (ask S x y a) (insert (x,y) F) where
  met := t.met.mono ask_sub
  fixed q h := by
    rcases mem_insert.mp h with rfl | h
    · exact known_ask
    exact (t.fixed q h).mono ask_sub
  entire d h e m z := ⟨t.entire d h.1 e m (fun q hq => z q (mem_insert_of_mem hq)),
    (z (x,y) (mem_insert_self ..)).trans h.2⟩

theorem query_step (t : Transcript S F) {b : Bill X}
    (ih : ∀ d ∈ S, ∀ G, Transcript (ask S x y d) G →
      ∃ p : Protocol X, p.Runs (ask S x y d) (fun e => b e - 1) G) :
    ∃ p : Protocol X, p.Runs S b F := by
  by_cases h : Known S x y
  · by_cases ne : S.Nonempty
    case neg => exact ⟨.output 0,fun d hd => (ne ⟨d,hd⟩).elim⟩
    obtain ⟨a,ha⟩ := ne
    have eq : ask S x y a = S := Set.Subset.antisymm ask_sub (fun d hd => ⟨hd,h d hd a ha⟩)
    have k := ih a ha F
    rw [eq] at k
    obtain ⟨p,hp⟩ := k t
    exact ⟨p,fun d hd => ⟨(hp d hd).1,(hp d hd).2.trans (sub_le_self _ zero_le_one)⟩⟩
  have branch (r : ℝ) : ∃ p : Protocol X, ∀ d ∈ S, d x y = r →
      p.valid d (insert (x,y) F) ∧ p.expected d ≤ b d - 1 := by
    by_cases ok : ∃ a ∈ S, a x y = r
    · obtain ⟨a,ha,ea⟩ := ok
      obtain ⟨p,hp⟩ := ih a ha _ (t.step a)
      exact ⟨p,fun d hd e => hp d ⟨hd,e.trans ea.symm⟩⟩
    exact ⟨.output 0,fun d hd e => (ok ⟨d,hd,e⟩).elim⟩
  choose next go using branch
  refine ⟨.query x y next, ?_⟩
  intro d hd
  obtain ⟨v,e⟩ := go (d x y) d hd rfl
  rw [valid,expected]
  refine ⟨⟨?_,fun g => h (t.fixed (x,y) g),
    fun g => h ((t.fixed (y,x) g).rev t.met),v⟩,le_sub_iff_add_le.mp e⟩
  rintro rfl
  exact h fun i hi j hj => ((t.met i hi).diag x).trans ((t.met j hj).diag x).symm

end Protocol

end
end Recover
