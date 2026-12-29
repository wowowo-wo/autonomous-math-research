import FourBalls.Scalar

/-! # The error at four prescribed radii and the median objective -/


namespace FourBalls
noncomputable section


variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X}
  {p q r s h e L D : ℝ}

def total (a b c d : X) : ℝ := sInf (Set.range (sumDist a b c d))

theorem total_le (a b c d y : X) : total a b c d ≤ sumDist a b c d y := by
  apply csInf_le _ (Set.mem_range_self y)
  exact ⟨0,by rintro _ ⟨z,rfl⟩; unfold sumDist; positivity⟩

theorem near_total (a b c d : X) (hh : 0 < h) :
    ∃ y, sumDist a b c d y < total a b c d + h := by
  have H : sInf (Set.range (sumDist a b c d)) < total a b c d + h :=
    lt_add_of_pos_right _ hh
  obtain ⟨u,⟨y,rfl⟩,w⟩ := exists_lt_of_csInf_lt ⟨_,Set.mem_range_self a⟩ H
  exact ⟨y,w⟩

def errors (a b c d : X) (p q r s : ℝ) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ x, Meets a b c d p q r s x e}

def defect (a b c d : X) (p q r s : ℝ) := sInf (errors a b c d p q r s)

theorem feasible (a b c d : X) (p q r s : ℝ) : (errors a b c d p q r s).Nonempty := by
  let v := max (max (dist a a-p) (dist a b-q)) (max (dist a c-r) (dist a d-s))
  refine ⟨max 0 v,le_max_left _ _,a,?_⟩
  constructor <;> rw [← sub_le_iff_le_add'] <;> unfold v <;>
    simp [le_max_iff]

theorem defect_le (nn : 0 ≤ e) (m : Meets a b c d p q r s x e) :
    defect a b c d p q r s ≤ e :=
  csInf_le (show BddBelow (errors a b c d p q r s) from ⟨0,fun _ h => h.1⟩) ⟨nn,x,m⟩

theorem better (lt : defect a b c d p q r s < e) :
    ∃ x, Meets a b c d p q r s x e := by
  obtain ⟨t,⟨_,x,m⟩,h⟩ := exists_lt_of_csInf_lt (feasible a b c d p q r s) lt
  exact ⟨x,by constructor <;> linarith [m.xa,m.xb,m.xc,m.xd]⟩

theorem median_lower (a b c d : X) (p q r s : ℝ) :
    max 0 ((total a b c d - (p+q+r+s))/4) ≤ defect a b c d p q r s := by
  apply le_csInf (feasible _ _ _ _ _ _ _ _)
  rintro t ⟨ht,x,m⟩
  exact scalar_lower (total_le a b c d) ht m

theorem median_upper (tri : Triple X h) (hh : 0 ≤ h) (v : Compatible a b c d p q r s) :
    defect a b c d p q r s ≤ max 0 ((total a b c d - (p+q+r+s))/4) + 3*h := by
  apply le_of_forall_pos_le_add
  intro δ pos
  obtain ⟨x,t⟩ := near_total a b c d pos
  let m := max 0 ((total a b c d - (p+q+r+s))/4)
  have nn : 0 ≤ m := le_max_left _ _
  have low : (total a b c d - (p+q+r+s))/4 ≤ m := le_max_right _ _
  obtain ⟨y,w⟩ := scalar_upper tri hh v (e := m+δ) (by linarith) (x := x) (by linarith)
  exact (defect_le (by linarith) w).trans (by change _ ≤ m + 3*h + δ;linarith)

end
end FourBalls
