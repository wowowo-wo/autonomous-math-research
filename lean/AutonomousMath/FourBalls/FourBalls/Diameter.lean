import FourBalls.Median

/-! # Diameter and circumradius of quadruples with repetitions -/


namespace FourBalls
noncomputable section


variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X}
  {p q r s h e L D : ℝ}

def diam (a b c d : X) :=
  max (max (max (dist a b) (dist a c)) (dist a d))
    (max (max (dist b c) (dist b d)) (dist c d))

def radius (a b c d : X) := defect a b c d 0 0 0 0

theorem diam_le : diam a b c d ≤ D ↔
    (dist a b ≤ D ∧ dist a c ≤ D ∧ dist a d ≤ D ∧
      dist b c ≤ D ∧ dist b d ≤ D ∧ dist c d ≤ D) := by
  simp only [diam,max_le_iff,and_assoc]

theorem bounds (a b c d : X) : Compatible a b c d (diam a b c d/2) (diam a b c d/2)
    (diam a b c d/2) (diam a b c d/2) := by
  obtain ⟨u,v,w,g,h,k⟩ := diam_le.mp (le_refl (diam a b c d))
  have nn := (dist_nonneg.trans u)
  constructor <;> linarith

theorem Compatible.diameter (v : Compatible a b c d p p p p) : diam a b c d ≤ 2*p := by
  exact diam_le.mpr (by
    rw [two_mul]
    exact ⟨v.ab,v.ac,v.ad,v.bc,v.bd,v.cd⟩)

theorem radius_between (a b c d : X) :
    diam a b c d/2 ≤ radius a b c d ∧ radius a b c d ≤ diam a b c d := by
  constructor
  · apply le_csInf (feasible _ _ _ _ _ _ _ _)
    rintro t ⟨_,x,v⟩
    have u (i j : X) (hi : dist x i ≤ 0+t) (hj : dist x j ≤ 0+t) :
        dist i j ≤ 2*t := by linarith [dist_triangle i x j,dist_comm i x]
    have bound := diam_le.mpr ⟨u _ _ v.xa v.xb,u _ _ v.xa v.xc,u _ _ v.xa v.xd,
      u _ _ v.xb v.xc,u _ _ v.xb v.xd,u _ _ v.xc v.xd⟩
    linarith
  · obtain ⟨u,v,w,_⟩ := diam_le.mp (le_refl (diam a b c d))
    have nn := dist_nonneg.trans u
    exact defect_le (x := a) nn (by constructor <;> simp [u,v,w,nn])

theorem diameter_sum (lower : ∀ y, L ≤ sumDist a b c d y) :
    L ≤ 4 * radius a b c d := by
  have g := median_lower a b c d 0 0 0 0
  have l := le_csInf (show (Set.range (sumDist a b c d)).Nonempty from
    ⟨_,Set.mem_range_self a⟩) (show ∀ t ∈ Set.range (sumDist a b c d), L ≤ t from
    by rintro _ ⟨y,rfl⟩;exact lower y)
  unfold radius
  change L ≤ total a b c d at l
  linarith [(le_max_right _ _).trans g]

end
end FourBalls
