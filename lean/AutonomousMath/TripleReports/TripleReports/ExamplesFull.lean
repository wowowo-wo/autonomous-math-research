import TripleReports.ExamplesBase

/-! # Sharp example for recovery of the full metric -/

namespace TripleReports.Examples

noncomputable section

open Label

variable {R : ℝ}

theorem near_mul (h : 1 ≤ R) {a : ℝ} (ha : 0 ≤ a) : Near R (R*a) a := by
  have hu : a ≤ R*a := by simpa using mul_le_mul_of_nonneg_right h ha
  refine ⟨le_rfl,hu.trans ?_⟩
  simpa using mul_le_mul_of_nonneg_right h (ha.trans hu)

theorem elementary (h : 1 ≤ R) :
    R ≤ R^3 ∧ 1 ≤ R^2 ∧ Near R R 1 ∧ Near R R (R^2) ∧ Near R (R^3) (R^2) := by
  have ht := pow_le_pow_right₀ h (show 1 ≤ 3 by decide)
  rw [pow_one] at ht
  have hs : 1 ≤ R^2 := one_le_pow₀ h
  refine ⟨ht,hs,?_,?_,?_⟩
  · simpa only [mul_one] using near_mul h (show (0:ℝ) ≤ 1 by exact zero_le_one)
  · obtain ⟨p,q⟩ := near_mul h (show 0 ≤ R by linarith)
    rw [pow_two]
    exact ⟨q,p⟩
  rw [show R^3 = R*R^2 from pow_succ' _ 2]
  exact near_mul h (by linarith)

/-- Only the pair `xy` has unequal lengths beyond the report tolerance. -/
def fullTable (R : ℝ) : Table
  | x,y | y,x => (fullFactor R,1)
  | y,_ | _,y => (R^3,R^2)
  | _,_ => (R,R^2)

theorem full_certified (h : 1 ≤ R) : Certified R (fullTable R) := by
  obtain ⟨ht,hs,n₁,n₂,n₃⟩ := elementary h
  have pr : 0 < R := by linarith
  have ps : 0 < R^2 := by linarith
  have pt : 0 < R^3 := by linarith
  have hf : R^3 ≤ fullFactor R := by unfold fullFactor; linarith
  constructor
  · intro i j
    cases i <;> cases j <;> rfl
  · intro i j
    have pa : 0 < fullFactor R ∧ (0:ℝ) < 1 := ⟨pt.trans_le hf,zero_lt_one⟩
    cases i <;> cases j <;> first | exact pa | exact ⟨pr,ps⟩ | exact ⟨pt,ps⟩
  have ss := Report.same ps.le le_rfl
  have rt := Report.sorted pr.le ht hf (by unfold fullFactor; rw [add_comm])
  have a : Good R (fullFactor R,1) (R,R^2) (R^3,R^2) :=
    good rt.bc.ab (Report.same zero_le_one hs) n₁ n₃
  have b : Good R (R^3,R^2) (R^3,R^2) (R,R^2) :=
    good (Report.same pr.le ht).ca ss n₂ n₃
  have c : Good R (R,R^2) (R,R^2) (R,R^2) :=
    good (Report.same pr.le le_rfl) ss n₂ n₂
  intro i j k ij jk
  cases ij <;> cases jk <;> first | exact a | exact b | exact c

/-- For every number of labels at least five the full-metric comparison
is attained at the pair of indices 0 and 1. -/
theorem full (n : ℕ) (hn : 5 ≤ n) (R : ℝ) (h : 1 ≤ R) :
    ∃ (d e : Fin n → Fin n → ℝ) (x y : Fin n), x ≠ y ∧
      IsMetric d ∧ IsMetric e ∧ Agree R d e ∧ d x y = fullFactor R * e x y := by
  have c := full_certified h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := fun eq => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val eq)
  refine ⟨_,_,i,j,ne,c.left n,c.right n,c.agree n,?_⟩
  rw [left,right,pair,ite_eq_right ne]
  change fullFactor R = fullFactor R * 1
  rw [mul_one]

end

end TripleReports.Examples
