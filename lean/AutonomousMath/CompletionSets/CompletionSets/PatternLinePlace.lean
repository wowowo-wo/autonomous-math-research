import CompletionSets.NecessityLine
import CompletionSets.Pattern
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Realizing prescribed positive line steps on selected vertices -/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical
open Finset

variable {X : Type*}

namespace Line

def onPath (n : ℕ) (v : ℕ → X) (x : X) := ∃ i, i ≤ n ∧ v i = x

def extend (S : X → Prop) (d : Table X) (B : ℝ) : Table X :=
  fun x y => if x = y then 0 else if S x ∧ S y then d x y else B

theorem extend_inside {S : X → Prop} {d : Table X} (m : Strict d) (B : ℝ)
    {x y : X} (hx : S x) (hy : S y) : extend S d B x y = d x y := by
  by_cases eq : x = y
  · simp [extend,eq,m.diag]
  simp [extend,hx,hy,eq]

theorem extend_strict (S : X → Prop) {d : Table X} {B : ℝ} (m : Strict d) (pos : 0 < B)
    (cost : ∀ x y, d x y ≤ B) : Strict (extend S d B) := by
  have cap (x y : X) : extend S d B x y ≤ B := by
    unfold extend
    split
    · exact pos.le
    split
    · exact cost x y
    exact le_rfl
  have lower (x y : X) : d x y ≤ extend S d B x y := by
    by_cases eq : x = y
    · simp [extend,eq,m.diag]
    unfold extend
    rw [ite_eq_right eq]
    split
    · exact le_rfl
    exact cost x y
  have nn (x y) := (m.nn x y).trans (lower x y)
  refine ⟨⟨nn,fun _ => by simp [extend],?_,?_⟩,fun ne => (m.pos ne).trans_le (lower _ _)⟩
  · intro x y
    unfold extend
    rw [eq_comm (a := x),m.symm x y]
    by_cases h : S x <;> simp [h]
  intro x y z
  by_cases xy : x = y
  · simp [extend,xy]
  by_cases yz : y = z
  · simp [extend,yz]
  by_cases hx : S x ∧ S z
  · rw [extend_inside m B hx.1 hx.2]
    exact (m.tri x y z).trans (add_le_add (lower x y) (lower y z))
  refine (cap x z).trans ?_
  by_cases l : S x
  · have r : ¬ (S y ∧ S z) := fun m => hx ⟨l,m.2⟩
    rw [show extend S d B y z = B by simp [extend,yz,r]]
    exact le_add_of_nonneg_left (nn _ _)
  rw [show extend S d B x y = B by simp [extend,xy,l]]
  exact le_add_of_nonneg_right (nn _ _)

variable {n : ℕ} {v : ℕ → X}

/-- Record the distances used on the path and the constant cost of all
pairs touching an additional point. -/
structure Realizes (n : ℕ) (v : ℕ → X) (l : ℕ → ℝ) (B : ℝ) (d : Table X) : Prop where
  metric : Strict d
  steps : ∀ i < n, d (v i) (v (i+1)) = l i
  total : d (v 0) (v n) = ∑ i ∈ range n, l i
  outside : ∀ x y, x ≠ y → ¬ (onPath n v x ∧ onPath n v y) → d x y = B

theorem place (hn : 1 ≤ n)
    (inj : ∀ i j, i < j → j ≤ n → v i ≠ v j)
    {l : ℕ → ℝ} (hl : ∀ i < n, 1 ≤ l i) {B : ℝ} (hb : (∑ i ∈ range n, l i) ≤ B) :
    ∃ d, Realizes n v l B d := by
  let F (i) := ∑ j ∈ range i, l j
  let f (x) := if h : onPath n v x then F h.choose else 0
  have coord (i : ℕ) (hi : i ≤ n) : f (v i) = F i := by
    have h : onPath n v (v i) := ⟨i,hi,rfl⟩
    have eq : h.choose = i := by
      rcases lt_trichotomy h.choose i with lt|eq|gt
      · exact (inj _ _ lt hi h.choose_spec.2).elim
      · exact eq
      exact (inj _ _ gt h.choose_spec.1 h.choose_spec.2.symm).elim
    rw [show f (v i) = F h.choose from dite_eq_left h,eq]
  have mono (i j) (ij : i ≤ j) (hj : j ≤ n) : F i ≤ F j :=
    sum_le_sum_of_subset_of_nonneg (range_mono ij) fun k hk _ =>
      zero_le_one.trans (hl k ((mem_range.mp hk).trans_le hj))
  have first : 1 ≤ F n :=
    (hl 0 hn).trans (single_le_sum (f := l)
      (fun i hi => zero_le_one.trans (hl _ (mem_range.mp hi))) (mem_range.mpr hn))
  have one : 1 ≤ B := first.trans hb
  have zero : F 0 = 0 := by simp [F]
  have range' (x) : 0 ≤ f x ∧ f x ≤ B := by
    unfold f
    split
    next h =>
      exact ⟨zero.ge.trans (mono 0 _ (Nat.zero_le _) h.choose_spec.1),
        (mono _ _ h.choose_spec.1 le_rfl).trans hb⟩
    exact ⟨le_rfl,zero_le_one.trans one⟩
  have m := Necessity.line_strict f
  have mem (i) (hi : i ≤ n) : onPath n v (v i) := ⟨i,hi,rfl⟩
  refine ⟨extend (onPath n v) (Necessity.line f) B,
    extend_strict _ m (zero_lt_one.trans_le one) (Necessity.line_ceiling one range'),?_,?_,?_⟩
  · intro i hi
    rw [extend_inside m B (mem i hi.le) (mem (i+1) hi)]
    exact Necessity.line_eq (hl i hi) (by
      rw [coord _ hi,coord _ hi.le]
      exact sum_range_succ l i)
  · rw [extend_inside m B (mem _ (Nat.zero_le _)) (mem n le_rfl)]
    exact Necessity.line_eq first (by rw [coord _ le_rfl,coord _ (Nat.zero_le _),zero,zero_add])
  intro x y ne out
  simp [extend,ne,out]

end Line

end
end CompletionSets.Pattern
