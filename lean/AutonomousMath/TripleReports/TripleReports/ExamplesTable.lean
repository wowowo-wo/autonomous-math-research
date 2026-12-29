import TripleReports.ExamplesFull

/-! # The two tables attaining the clipped comparison -/

namespace TripleReports.Examples

noncomputable section

open Label

variable {R : ℝ}

/-- The largest entry in the second table is the clipped factor divided by `R`. -/
def height (R : ℝ) := min (R^4) (R^2+1)

theorem height_bounds (h : 1 ≤ R) :
    R^2 ≤ height R ∧ height R ≤ R^2+R^2 ∧ clipFactor R = R*height R ∧
    R^3 ≤ clipFactor R ∧ clipFactor R ≤ R+R^3 ∧
    Near R (clipFactor R) (height R) ∧ Near R (R^3) (height R) := by
  have pr : 0 ≤ R := by linarith
  have ps : 1 ≤ R^2 := one_le_pow₀ h
  have lo : R^2 ≤ height R := le_min (pow_le_pow_right₀ h (by decide)) (by linarith)
  have hi : height R ≤ R^2+R^2 := (min_le_right _ _).trans (by linarith)
  have ht : R^3 ≤ clipFactor R :=
    le_min (pow_le_pow_right₀ h (by decide)) (by unfold fullFactor; linarith)
  have eq : clipFactor R = R*height R := by
    rw [height,clipFactor,fullFactor,mul_min_of_nonneg _ _ pr,mul_add,mul_one,
      ← pow_succ',← pow_succ']
  refine ⟨lo,hi,eq,ht,?_,?_,?_⟩
  · rw [add_comm]; exact min_le_right _ _
  · rw [eq]; exact near_mul h (by linarith)
  · rw [eq] at ht
    exact ⟨ht,by rw [← pow_succ']; exact min_le_left _ _⟩

/-- Both arrays are recorded together, with the last case including all
pairs of distinct copies of `z`. Entries on the diagonal are set by `pair`. -/
def clipTable (R : ℝ) : Table
  | x,y | y,x => (clipFactor R,1)
  | x,u | u,x | y,v | v,y => (R,height R)
  | x,v | v,x | y,u | u,y | z,v | v,z => (clipFactor R,height R)
  | y,z | z,y | u,v | v,u => (R^3,R^2)
  | _,_ => (R,R^2)

theorem clip_certified (h : 1 ≤ R) : Certified R (clipTable R) := by
  obtain ⟨ht,hs,n₁,n₂,n₃⟩ := elementary h
  obtain ⟨sh,hh,_,td,du,nd,nh⟩ := height_bounds h
  have pr : 0 < R := by linarith
  have ps : 0 < R^2 := by linarith
  have pt := pr.trans_le ht
  have pd := pt.trans_le td
  have ph := ps.trans_le sh
  constructor
  · intro i j
    cases i <;> cases j <;> rfl
  · intro i j
    cases i <;> cases j <;>
      first | exact ⟨pr,ps⟩ | exact ⟨pd,zero_lt_one⟩ | exact ⟨pr,ph⟩ |
              exact ⟨pd,ph⟩ | exact ⟨pt,ps⟩
  -- The first table has only four possible lists of ordered lengths.
  have rrr := Report.same pr.le le_rfl
  have rtt := Report.same pr.le ht
  have rdd := Report.same pr.le (ht.trans td)
  have rtd := Report.sorted pr.le ht td du
  -- The second table has five. The unit edge occurs only on x,y.
  have oss := Report.same zero_le_one hs
  have ohh := Report.same zero_le_one (hs.trans sh)
  have sss := Report.same ps.le le_rfl
  have ssh := Report.sorted ps.le le_rfl sh hh
  have shh := Report.same ps.le sh
  intro i j k ij jk
  cases ij <;> cases jk
  · exact good rdd.ab ohh n₁ nd      -- xyu
  · exact good rdd.ca ohh n₁ nd      -- xyv
  · exact good rtd.bc.ab oss n₁ n₃  -- xyz
  · exact good rtd.bc shh.ca n₂ nh   -- xuv
  · exact good rrr ssh.ca n₂ n₂      -- xuz
  · exact good rdd.ab shh.ab n₂ nd   -- xvz
  · exact good rrr sss n₂ n₂         -- xzz
  · exact good rtd.bc.ab shh.ca n₂ nh -- yuv
  · exact good rtd.ca ssh.ca n₂ n₃  -- yuz
  · exact good rtd shh.ab n₂ nh      -- yvz
  · exact good rtt.ca sss n₂ n₃      -- yzz
  · exact good rtd.ab ssh n₂ n₃      -- uvz
  · exact good rrr sss n₂ n₂         -- uzz
  · exact good rdd.ca shh.ca n₂ nd   -- vzz
  · exact good rrr sss n₂ n₂         -- zzz

theorem clip_bounds (h : 1 ≤ R) (i j : Label) :
    (clipTable R i j).1 ≤ clipFactor R ∧ (clipTable R i j).2 ≤ height R := by
  obtain ⟨ht,hs,_⟩ := elementary h
  obtain ⟨sh,_,_,td,_⟩ := height_bounds h
  have rd := ht.trans td
  have oh := hs.trans sh
  cases i <;> cases j <;>
    first | exact ⟨le_rfl,oh⟩ | exact ⟨le_rfl,le_rfl⟩ | exact ⟨rd,le_rfl⟩ |
            exact ⟨td,sh⟩ | exact ⟨rd,sh⟩

end

end TripleReports.Examples
