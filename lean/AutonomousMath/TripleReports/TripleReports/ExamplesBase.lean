import TripleReports.Basic
import Mathlib.Order.Fin.Basic

/-! # Certifying metrics given by a five-label table

There are four distinguished labels and a nonempty class of copies of
the fifth label. A certificate for each increasing triple records the
three triangle inequalities in both arrays and compares both reports.
-/

namespace TripleReports.Examples

noncomputable section

inductive Label
  | x | y | u | v | z
  deriving DecidableEq

open Label

variable {n : ℕ} {R : ℝ}

def label (i : Fin n) : Label :=
  if i.val = 0 then x else if i.val = 1 then y else
  if i.val = 2 then u else if i.val = 3 then v else z

/-- The possible label pairs in increasing order of indices. -/
inductive Before : Label → Label → Prop
  | xy : Before x y
  | xu : Before x u
  | xv : Before x v
  | xz : Before x z
  | yu : Before y u
  | yv : Before y v
  | yz : Before y z
  | uv : Before u v
  | uz : Before u z
  | vz : Before v z
  | zz : Before z z

theorem before {i j : Fin n} (h : i < j) : Before (label i) (label j) := by
  unfold label
  split_ifs <;> first | constructor | omega

/-- The two smallest edge lengths of a metric triangle. -/
structure Report (a b c r s : ℝ) : Prop where
  left : a ≤ b+c
  center : b ≤ a+c
  right : c ≤ a+b
  lo : first a b c = r
  mid : middle a b c = s

variable {a b c r s : ℝ}

theorem Report.sorted (p : 0 ≤ a) (h : a ≤ b) (k : b ≤ c) (t : c ≤ a+b) :
    Report a b c a b := by
  refine ⟨by linarith,by linarith,t,?_,?_⟩
  · rw [first,min_eq_left k,min_eq_left h]
  rw [middle,min_eq_left h,min_eq_left (h.trans k),min_eq_left k,max_eq_right h,max_eq_right h]

theorem Report.same (p : 0 ≤ a) (h : a ≤ b) : Report a b b a b :=
  .sorted p h le_rfl (by linarith)

theorem Report.ab (h : Report a b c r s) : Report b a c r s := by
  refine ⟨h.center,h.left,by rw [add_comm]; exact h.right,?_,?_⟩
  · rw [← h.lo,first,first]
    ac_rfl
  rw [← h.mid,middle,middle,min_comm b a,max_comm (min b c)]

theorem Report.bc (h : Report a b c r s) : Report a c b r s := by
  refine ⟨by rw [add_comm]; exact h.left,h.right,h.center,?_,?_⟩
  · rw [← h.lo,first,first,min_comm c b]
  rw [← h.mid,middle,middle,min_comm c b]
  ac_rfl

theorem Report.ca (h : Report a b c r s) : Report c b a r s := h.ab.bc.ab

abbrev Pair := ℝ × ℝ
abbrev Table := Label → Label → Pair

/-- A simultaneous certificate for one triple in the two arrays. -/
structure Good (R : ℝ) (p q t : Pair) : Prop where
  left : p.1 ≤ q.1+t.1 ∧ q.1 ≤ p.1+t.1 ∧ t.1 ≤ p.1+q.1
  right : p.2 ≤ q.2+t.2 ∧ q.2 ≤ p.2+t.2 ∧ t.2 ≤ p.2+q.2
  lo : Near R (first p.1 q.1 t.1) (first p.2 q.2 t.2)
  mid : Near R (middle p.1 q.1 t.1) (middle p.2 q.2 t.2)

variable {p q t : Pair}

theorem good {r' s' : ℝ} (h : Report p.1 q.1 t.1 r s) (h' : Report p.2 q.2 t.2 r' s')
    (lo : Near R r r') (mid : Near R s s') : Good R p q t := by
  exact ⟨⟨h.left,h.center,h.right⟩,⟨h'.left,h'.center,h'.right⟩,
    by rw [h.lo,h'.lo]; exact lo,by rw [h.mid,h'.mid]; exact mid⟩

theorem Good.ab (g : Good R p q t) : Good R q p t := by
  have l : Report p.1 q.1 t.1 _ _ := ⟨g.left.1,g.left.2.1,g.left.2.2,rfl,rfl⟩
  have r : Report p.2 q.2 t.2 _ _ := ⟨g.right.1,g.right.2.1,g.right.2.2,rfl,rfl⟩
  exact good l.ab r.ab g.lo g.mid

theorem Good.bc (g : Good R p q t) : Good R p t q := by
  have l : Report p.1 q.1 t.1 _ _ := ⟨g.left.1,g.left.2.1,g.left.2.2,rfl,rfl⟩
  have r : Report p.2 q.2 t.2 _ _ := ⟨g.right.1,g.right.2.1,g.right.2.2,rfl,rfl⟩
  exact good l.bc r.bc g.lo g.mid

/-- On the diagonal we use zero. Two different copies of `z` use
the entry indexed by `(z,z)` of the table. -/
def pair (w : Table) (i j : Fin n) : Pair :=
  if i = j then (0,0) else w (label i) (label j)

def left (w : Table) (i j : Fin n) : ℝ := (pair w i j).1
def right (w : Table) (i j : Fin n) : ℝ := (pair w i j).2

structure Certified (R : ℝ) (w : Table) : Prop where
  symm : ∀ i j, w i j = w j i
  pos : ∀ i j, 0 < (w i j).1 ∧ 0 < (w i j).2
  test : ∀ ⦃i j k⦄, Before i j → Before j k → Good R (w i j) (w i k) (w j k)

variable {w : Table}

theorem Certified.symm_pair (h : Certified R w) (i j : Fin n) : pair w i j = pair w j i := by
  by_cases e : i = j
  · rw [e]
  rw [pair,pair,ite_eq_right e,ite_eq_right (Ne.symm e),h.symm]

theorem Certified.all (h : Certified R w) {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Good R (pair w i j) (pair w i k) (pair w j k) := by
  have inc {p q t : Fin n} (pq : p < q) (qt : q < t) :
      Good R (pair w p q) (pair w p t) (pair w q t) := by
    rw [pair,pair,pair,ite_eq_right pq.ne,ite_eq_right (pq.trans qt).ne,ite_eq_right qt.ne]
    exact h.test (before pq) (before qt)
  rcases lt_or_gt_of_ne ij with a|a
  · rcases lt_or_gt_of_ne jk with b|b
    · exact inc a b
    rw [h.symm_pair j k]
    rcases lt_or_gt_of_ne ik with c|c
    · exact (inc c b).ab
    rw [h.symm_pair i k]
    exact (inc c a).bc.ab
  rw [h.symm_pair i j]
  rcases lt_or_gt_of_ne ik with b|b
  · exact (inc a b).bc
  rw [h.symm_pair i k]
  rcases lt_or_gt_of_ne jk with c|c
  · exact (inc c b).ab.bc
  rw [h.symm_pair j k]
  exact (inc c a).ab.bc.ab

private theorem metric {d : Fin n → Fin n → ℝ} (refl : ∀ i, d i i = 0)
    (pos : ∀ i j, i ≠ j → 0 < d i j) (symm : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i k ≤ d i j + d j k) :
    IsMetric d := by
  have nn (i j : Fin n) : 0 ≤ d i j := by
    by_cases h : i = j
    · rw [h,refl]
    exact (pos i j h).le
  refine ⟨nn,refl,pos,symm,fun i j k => ?_⟩
  by_cases a : i = j
  · rw [a,refl,zero_add]
  by_cases b : i = k
  · rw [b,refl]
    exact add_nonneg (nn _ _) (nn _ _)
  by_cases c : j = k
  · rw [c,refl,add_zero]
  exact tri i j k a b c

theorem Certified.left (h : Certified R w) (n : ℕ) : IsMetric (left (n := n) w) := by
  apply metric
  · intro i; simp [Examples.left,pair]
  · intro i j e
    rw [Examples.left,pair,ite_eq_right e]
    exact (h.pos _ _).1
  · intro i j; exact congrArg Prod.fst (h.symm_pair i j)
  exact fun _ _ _ a b c => (h.all a b c).left.2.1

theorem Certified.right (h : Certified R w) (n : ℕ) : IsMetric (right (n := n) w) := by
  apply metric
  · intro i; simp [Examples.right,pair]
  · intro i j e
    rw [Examples.right,pair,ite_eq_right e]
    exact (h.pos _ _).2
  · intro i j; exact congrArg Prod.snd (h.symm_pair i j)
  exact fun _ _ _ a b c => (h.all a b c).right.2.1

theorem Certified.agree (h : Certified R w) (n : ℕ) :
    Agree R (Examples.left (n := n) w) (Examples.right w) :=
  fun _ _ _ a b c => ⟨(h.all a b c).lo,(h.all a b c).mid⟩

end

end TripleReports.Examples
