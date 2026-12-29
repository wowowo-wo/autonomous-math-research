import Recover.LowerProbe

/-! # Adaptive decision trees

A deterministic query tree may branch on any exact real answer. It outputs an
arbitrary table at a leaf. Its trace records the distinct queried pairs. The
query count includes repetitions. Taking a finite mixture of these trees
gives a randomized algorithm with a common tape on every possible input.
-/

namespace Recover
open Finset
open scoped Classical
noncomputable section

/-- A well-founded decision tree for distance queries. -/
inductive ProbeTree (X : Type) where
  | leaf (a : Table X)
  | ask (p : X × X) (next : ℝ → ProbeTree X)

namespace ProbeTree
variable {X : Type} {C I Ω : Type*}

def output : ProbeTree X → Table X → Table X
  | .leaf a, _ => a
  | .ask p next, d => output (next (d p.1 p.2)) d

def trace : ProbeTree X → Table X → Finset (X × X)
  | .leaf _, _ => ∅
  | .ask p next, d => insert p (trace (next (d p.1 p.2)) d)

def queries : ProbeTree X → Table X → ℕ
  | .leaf _, _ => 0
  | .ask p next, d => queries (next (d p.1 p.2)) d + 1

theorem card_trace_le (T : ProbeTree X) (d : Table X) :
    (T.trace d).card ≤ T.queries d := by
  induction T with
  | leaf a => simp [trace, queries]
  | ask p next ih =>
    rw [trace, queries]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

/-- Run the two inputs together until the first query with different answers. -/
theorem first_difference (T : ProbeTree X) (d e : Table X)
    (h : T.output d ≠ T.output e) :
    ∃ p ∈ T.trace d, p ∈ T.trace e ∧ d p.1 p.2 ≠ e p.1 p.2 := by
  induction T with
  | leaf a => simp [output] at h
  | ask p next ih =>
    rw [trace, trace]
    by_cases he : d p.1 p.2 = e p.1 p.2
    · rw [output, output, he] at h
      rw [he]
      obtain ⟨q, qd, qe, hq⟩ := ih _ h
      exact ⟨q, mem_insert_of_mem qd, mem_insert_of_mem qe, hq⟩
    · exact ⟨p, mem_insert_self _ _, mem_insert_self _ _, he⟩

theorem consistent (T : Ω → ProbeTree X) (D : (C → I) → Table X) :
    ProbeConsistent D (fun t z => (T t).output (D z)) (fun t z => (T t).trace (D z)) :=
  fun t z u => first_difference (T t) (D z) (D u)

/-- The coupling bound for randomized adaptive decision trees. -/
theorem lower [Fintype C] [Fintype I] [Nonempty I] [Fintype Ω]
    (D : (C → I) → Table X) (hgap : UnitGap D) (ht : OneTest D)
    (w : Ω → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (T : Ω → ProbeTree X)
    (ha : Reliable w (1/2) (fun t z => (T t).output (D z)) D) :
    ∃ z, (Fintype.card C : ℝ) * (Fintype.card I - 1 : ℝ) / 6 ≤
      ∑ t, w t * ((T t).queries (D z) : ℝ) := by
  obtain ⟨z, hz⟩ := probe_lower D hgap ht w hw hw1 _ _ (consistent T D) ha
  refine ⟨z, hz.trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hw t))⟩
  exact Nat.cast_le.mpr (card_trace_le _ _)

end ProbeTree
end
end Recover
