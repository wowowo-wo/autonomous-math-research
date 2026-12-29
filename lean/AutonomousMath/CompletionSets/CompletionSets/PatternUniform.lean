import CompletionSets.Pattern
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-! # Constant budgets and paths without exact chords

A transfer edge contributes minus the common budget. Cutting at such
an edge leaves two shorter paths, each covered by one budget. For
finite label sets the path sums form a finite set and have a maximum.
-/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical
open Finset

variable {X : Type*} {P : Spec X} {r : ℝ} {n : ℕ} {v : ℕ → X}

def Constant (P : Spec X) (r : ℝ) : Prop := ∀ x y, x ≠ y → P.b x y = r

/-- The zero value includes the empty path, even on an empty set. -/
def pathSums (P : Spec X) : Set ℝ := {a | a = 0 ∨
  ∃ (n : ℕ) (v : ℕ → X), chordless P n v ∧ (∀ i, i < n → P.E (v i) (v (i+1))) ∧
    a = ∑ i ∈ range n, P.δ (v i) (v (i+1))}

theorem Criterion.paths (h : Criterion P) (hr : 0 ≤ r) (b : Constant P r) :
    ∀ a ∈ pathSums P, a ≤ r := by
  rintro _ (rfl|⟨n,v,clean,edges,rfl⟩)
  · exact hr
  match n with
  | 0 => simpa using hr
  | 1 =>
    have ne := clean.1 0 1 (by decide) le_rfl
    simpa using (h.edge _ _ ne (edges 0 (by decide))).trans_eq (b _ _ ne)
  | n+2 =>
    have ne := clean.1 0 (n+2) (by omega) le_rfl
    exact (h.path _ v (fun _ => false) (by omega) clean edges).trans_eq (b _ _ ne)

private theorem one_edge (paths : ∀ a ∈ pathSums P, a ≤ r)
    {x y : X} (ne : x ≠ y) (obs : P.E x y) : P.δ x y ≤ r := by
  let v : ℕ → X := fun i => if i = 0 then x else y
  refine paths _ (.inr ⟨1,v,⟨?_,?_⟩,?_,?_⟩)
  · intro i j ij hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact ne
  · intro i j ij hj
    omega
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact obs
  simp [v]

private theorem tagged (paths : ∀ a ∈ pathSums P, a ≤ r) (b : Constant P r)
    (n : ℕ) (v : ℕ → X) (t : ℕ → Bool) (clean : chordless P n v)
    (valid : ∀ i, i < n → legal P (v i) (v (i+1)) (t i)) :
    (∑ i ∈ range n, gain P (v i) (v (i+1)) (t i)) ≤ r := by
  induction n using Nat.strong_induction_on generalizing v t with
  | ind n ih =>
    by_cases cut : ∃ i < n, t i = true
    · obtain ⟨i,hi,yes⟩ := cut
      let m := n - (i+1)
      have len : n = i+1+m := by unfold m; omega
      have first : chordless P i v := by
        exact ⟨fun j k h u => clean.1 j k h (by omega),
          fun j k h u => clean.2 j k h (by omega)⟩
      have last : chordless P m (fun j => v (i+1+j)) := by
        exact ⟨fun j k h u => clean.1 (i+1+j) (i+1+k) (by omega) (by omega),
          fun j k h u => clean.2 (i+1+j) (i+1+k) (by omega) (by omega)⟩
      have left := ih i hi v t first (fun j hj => valid j (by omega))
      have right := ih m (by omega) _ (fun j => t (i+1+j)) last
        (fun j hj => valid (i+1+j) (by omega))
      have mid : gain P (v i) (v (i+1)) (t i) = -r := by
        rw [yes]
        exact congrArg Neg.neg (b _ _ (clean.1 i (i+1) (by omega) hi))
      rw [len,sum_range_add,sum_range_succ,mid]
      exact (add_le_add (add_le_add_left left _) right).trans_eq (by simp)
    have no (i : ℕ) (hi : i < n) : t i = false :=
      Bool.eq_false_iff.mpr (fun h => cut ⟨i,hi,h⟩)
    refine paths _ (.inr ⟨n,v,clean,?_,?_⟩)
    · intro i hi
      have obs := valid i hi
      rw [no i hi] at obs
      exact obs
    refine sum_congr rfl fun i hi => ?_
    rw [no i (mem_range.mp hi)]
    rfl

theorem criterion_uniform (hr : 0 ≤ r) (b : Constant P r) :
    Criterion P ↔ ∀ a ∈ pathSums P, a ≤ r := by
  refine ⟨fun h => h.paths hr b,fun h => ⟨?_,?_⟩⟩
  · intro x y ne obs
    exact (one_edge h ne obs).trans_eq (b x y ne).symm
  intro n v t hn clean valid
  rw [b _ _ (clean.1 0 n (by omega) le_rfl)]
  exact tagged h b n v t clean valid


private def totals [Fintype X] (P : Spec X) : ℕ → Finset ℝ
  | 0 => {0}
  | m+1 =>
    let S := totals P m
    S ∪ (S ×ˢ (univ : Finset (X × X))).image (fun p => p.1 + P.δ p.2.1 p.2.2)

private theorem totals_zero [Fintype X] (P : Spec X) (m : ℕ) : 0 ∈ totals P m := by
  induction m with
  | zero => exact mem_singleton_self _
  | succ _ ih => exact mem_union_left _ ih

private theorem totals_mem [Fintype X] (P : Spec X) (v : ℕ → X) {m : ℕ} (hn : n ≤ m) :
    (∑ i ∈ range n, P.δ (v i) (v (i+1))) ∈ totals P m := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    simpa using totals_zero P 0
  | succ m ih =>
    cases n with
    | zero => simpa using totals_zero P (m+1)
    | succ n =>
      rw [sum_range_succ]
      exact mem_union_right _ (mem_image.mpr
        ⟨((∑ i ∈ range n, P.δ (v i) (v (i+1))),v n,v (n+1)),
          mem_product.mpr ⟨ih (n := n) (by omega),mem_univ _⟩,rfl⟩)

theorem chordless.card [Fintype X] (clean : chordless P n v) :
    n+1 ≤ Fintype.card X := by
  have inj : Function.Injective (fun i : Fin (n+1) => v i.val) := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (clean.1 _ _ l (Nat.le_of_lt_succ j.isLt) eq).elim
    · exact l
    exact (clean.1 _ _ l (Nat.le_of_lt_succ i.isLt) eq.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem path_max_exists [Finite X] (P : Spec X) : ∃ a, IsGreatest (pathSums P) a := by
  let _ := Fintype.ofFinite X
  let S := (totals P (Fintype.card X)).filter (fun z => z ∈ pathSums P)
  have mem (a : ℝ) (ha : a ∈ pathSums P) : a ∈ S := by
    refine mem_filter.mpr ⟨?_,ha⟩
    rcases ha with rfl|⟨n,v,clean,_,rfl⟩
    · exact totals_zero _ _
    exact totals_mem P v ((Nat.le_succ n).trans clean.card)
  have ne : S.Nonempty := ⟨0,mem _ (Or.inl rfl)⟩
  exact ⟨S.max' ne,(mem_filter.mp (max'_mem _ ne)).2,fun _ ha => le_max' _ _ (mem _ ha)⟩

def maxPath [Finite X] (P : Spec X) : ℝ := (path_max_exists P).choose

theorem maxPath_spec [Finite X] (P : Spec X) : IsGreatest (pathSums P) (maxPath P) :=
  (path_max_exists P).choose_spec

/-- The exact uniform budget is the largest sum of changes on a simple
observed path without an exact chord, including a chord joining its ends. -/
theorem criterion_maxPath [Finite X] (hr : 0 ≤ r) (b : Constant P r) :
    Criterion P ↔ maxPath P ≤ r := by
  rw [criterion_uniform hr b]
  have m := maxPath_spec P
  exact ⟨fun h => h _ m.1,fun h _ ha => (m.2 ha).trans h⟩

end
end CompletionSets.Pattern
