import CompletionSets.PatternLineData
import CompletionSets.PatternLinePlace

/-! # Long and contracted line metrics force the path inequalities -/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical
open Finset

variable {X : Type*}

namespace Line
variable {P : Spec X} {n : ℕ} {v : ℕ → X} {t : ℕ → Bool} {B : ℝ} {d e : Table X}

/-- Unit lengths on transfer steps and a full unit left over after each
observed step contracts by its allowed change. -/
def long (P : Spec X) (v : ℕ → X) (t : ℕ → Bool) (i : ℕ) :=
  if t i then 1 else 1 + P.δ (v i) (v (i+1))

theorem long_ge (P : Spec X) (v : ℕ → X) (t : ℕ → Bool) (i : ℕ) :
    1 ≤ long P v t i := by
  unfold long
  split
  · exact le_rfl
  exact le_add_of_nonneg_right (P.dn _ _)

theorem adjacent (old : Realizes n v (long P v t) B d)
    (new : Realizes n v (fun _ => 1) B e) {i : ℕ} (hi : i < n) :
    close P d e (v i) (v (i+1)) := by
  rw [close,old.steps i hi,new.steps i hi]
  have nn := P.dn (v i) (v (i+1))
  unfold long
  split <;> constructor <;> linarith only [nn]

/-- Inside the line every exact observed edge must be consecutive.
The two extensions agree on all pairs touching the outside. -/
theorem exact_ok (old : Realizes n v (long P v t) B d)
    (new : Realizes n v (fun _ => 1) B e) (free : chordless P n v) :
    ∀ x y, x ≠ y → P.H x y → close P d e x y := by
  have forward (i j) (ij : i < j) (hj : j ≤ n) (m : P.H (v i) (v j)) :
      close P d e (v i) (v j) := by
    have eq : j = i+1 := by
      by_contra bad
      exact free.2 i j (by omega) hj m
    rw [eq]
    exact adjacent old new (ij.trans_le hj)
  intro x y ne m
  by_cases inside : onPath n v x ∧ onPath n v y
  · obtain ⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩ := inside
    rcases lt_trichotomy i j with lt|eq|gt
    · exact forward i j lt hj m
    · exact (ne (congrArg v eq)).elim
    exact close_symm old.metric new.metric (forward j i gt hi (P.hs _ _ m))
  exact close_equal P ((old.outside x y ne inside).trans (new.outside x y ne inside).symm)

theorem walk_length (m : Strict d) (v : ℕ → X) (n : ℕ) :
    d (v 0) (v n) ≤ ∑ i ∈ range n, d (v i) (v (i+1)) := by
  induction n with
  | zero => simp [m.diag]
  | succ n ih =>
    rw [sum_range_succ]
    exact (m.tri _ (v n) _).trans (add_le_add ih le_rfl)

theorem path_bound (h : Works P) (hn : 1 ≤ n) (free : chordless P n v)
    (ok : ∀ i, i < n → legal P (v i) (v (i+1)) (t i)) :
    (∑ i ∈ range n, gain P (v i) (v (i+1)) (t i)) ≤ P.b (v 0) (v n) := by
  let B := ∑ i ∈ range n, long P v t i
  have old_size : (∑ i ∈ range n, long P v t i) ≤ B := le_rfl
  have new_size : (∑ _i ∈ range n, (1:ℝ)) ≤ B :=
    sum_le_sum fun i _ => long_ge _ _ _ i
  obtain ⟨d,old⟩ := place hn free.1 (fun i _ => long_ge P v t i) old_size
  obtain ⟨e,new⟩ := place hn free.1 (l := fun _ => 1) (fun _ _ => le_rfl) new_size
  obtain ⟨q,m,near,fixed⟩ := transfer h old.metric new.metric (exact_ok old new free)
  have each (i) (hi : i ∈ range n) :
      q (v i) (v (i+1)) + gain P (v i) (v (i+1)) (t i) ≤ long P v t i := by
    have lt := mem_range.mp hi
    by_cases tag : t i = true
    · have up := (near (v i) (v (i+1))).2
      rw [old.steps i lt] at up
      simp only [gain,long,tag,ite_true] at up ⊢
      linarith only [up]
    have obs : P.E (v i) (v (i+1)) := by simpa [legal,tag] using ok i lt
    rw [fixed _ _ (free.1 i (i+1) (Nat.lt_succ_self _) lt) obs (adjacent old new lt),
      new.steps i lt]
    simp [gain,long,tag]
  have total := sum_le_sum each
  rw [sum_add_distrib] at total
  linarith only [total,walk_length m v n,(near (v 0) (v n)).1,old.total]

end Line

end
end CompletionSets.Pattern
