import Bic.Endpoints

/-! # Uniform gaps for the antipodes in the compact sphere -/
namespace Bic.Sector

set_option maxHeartbeats 800000
theorem sep_diff (i j : ℕ) (hij : i ≠ j) :
    gauge (posEnd i) (negEnd j) ≤ 2*ρ-width i-width j := by
  have he := (rise_bound i).2.2
  have hf := (rise_bound j).2.2
  have hi := (tilt_bound i).1
  have hj := (tilt_bound j).1
  have ht := (tilt_bound i).2
  have hu := (tilt_bound j).2
  have hw := (width_bound i).2
  have hv := (width_bound j).2
  have hk := tilt_sep i j hij
  simp only [posEnd,negEnd,gauge,cost]
  unfold ρ at *
  apply max_le
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · apply ell_le (by linarith)
    nlinarith only [he,hf,hk,sq_nonneg (rise i-rise j),sq_nonneg (width i+width j),
      (width_bound i).1,(width_bound j).1]

theorem sep_same (i j : ℕ) (p q : Sector)
    (he : |p.r-q.r| = |tilt i-tilt j|) (hf : |p.x-q.x| = |rise i-rise j|) :
    gauge p q ≤ 2*ρ-width i-width j := by
  refine (cost_le _ _).trans ?_
  rw [he,hf]
  have hi := tilt_bound i
  have hj := tilt_bound j
  have ht := rise_bound i
  have hu := rise_bound j
  have hw := (width_bound i).2
  have hv := (width_bound j).2
  unfold ρ at *
  have ea : |tilt i-tilt j| ≤ 1/8000 := abs_le.mpr ⟨by linarith,by linarith⟩
  have eb : |rise i-rise j| ≤ 1/1000 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem cross (i j : ℕ) (hij : i ≠ j)
    (p : Sector) (hp : p ∈ ({posEnd i,negEnd i} : Set Sector))
    (q : Sector) (hq : q ∈ ({posEnd j,negEnd j} : Set Sector)) :
    gauge p q ≤ 2*ρ-width i-width j := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · apply sep_same <;> simp [posEnd]
  · exact sep_diff i j hij
  · rw [gauge_comm]
    linarith only [sep_diff j i hij.symm]
  · apply sep_same
    · simp only [negEnd]
      rw [show 1-tilt i-(1-tilt j)=tilt j-tilt i by ring,abs_sub_comm]
    · simp only [negEnd]
      rw [show 5*ρ-rise i-(5*ρ-rise j)=rise j-rise i by ring,abs_sub_comm]

def far : Sector := axis 4 (by norm_num)
theorem pole_bounds (i : ℕ) (x : Sector) (hx : x ∈ ({posEnd i,negEnd i} : Set Sector)) :
    gauge o x ≤ 1+ρ-width i ∧ gauge far x ≤ 3+ρ-width i := by
  have he : 1-1/8000 ≤ x.r ∧ x.r ≤ 1+1/8000 := by
    have := tilt_bound i
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> simp only [posEnd,negEnd] <;> constructor <;> linarith
  have hw := (width_bound i).2
  have hf : far.r = 4 := rfl
  rw [gauge_comm o,gauge_o,gauge_of_double (show 2*x.r ≤ far.r by linarith),hf]
  unfold ρ at *
  constructor <;> linarith
end Bic.Sector
