import Bic.ArcMesh

/-! # Second-order approximation of the sector norm -/
noncomputable section
namespace Bic.Sector.Arc

abbrev Family := Bool × Bool

def dir (s : Bool) : ℝ := if s then 1 else -1
lemma dir_abs (s : Bool) : |dir s| = 1 := by cases s <;> norm_num [dir]
lemma dir_sq (s : Bool) : (dir s)^2 = 1 := by cases s <;> norm_num [dir]

def form (m : ℝ) (s : Family) (k : ℕ) (d z : ℝ) :=
  if s.1 then (node m k*d/2 + ordinate m (node m k)*dir s.2*z)/m else dir s.2*d

variable {m k : ℕ} {d z : ℝ}

lemma form_sub (m : ℝ) (s : Family) (k : ℕ) (x y d z : ℝ) :
    form m s k (x-d) (y-z) = form m s k x y - form m s k d z := by
  unfold form
  split <;> ring

lemma form_le (hm : 0 < m) (hk : k ≤ m) (s : Family) (d z : ℝ) :
    form m s k d z ≤ cost d z := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold form
  split
  · apply le_trans _ (le_max_right _ _)
    rw [div_le_iff₀ hp]
    let u := node m k
    let v := ordinate m u * dir s.2
    have hv : u^2+v^2=(m:ℝ)^2 := by
      unfold v
      rw [mul_pow,dir_sq,mul_one]
      linarith only [(bounds (node_bound hk)).2.2]
    have hb : (u*d/2 + v*z)^2 ≤ (ell d z * m)^2 := by
      rw [mul_pow,ell_sq,← hv]
      linarith only [sq_nonneg (u*z-v*d/2)]
    exact le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg
      (ell_nonneg d z) hp.le)).mp (by rw [sq_abs]; exact hb))
  · apply le_trans _ (le_max_left _ _)
    exact (le_abs_self _).trans_eq (by rw [abs_mul,dir_abs,one_mul])

lemma normed_coordinate (hm : 0 < m) (hd : |d| < ell d z) :
    ∃ u : ℝ, |u| ≤ (m:ℝ)/2 ∧ u * ell d z = m*d/2 ∧
      ordinate m u * ell d z = m*|z| := by
  have he := (abs_nonneg _).trans_lt hd
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  let u := ((m:ℝ)*d/2)/ell d z
  have hu : |u| ≤ (m:ℝ)/2 := by
    unfold u
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos he,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_le_iff₀ he]
    linarith only [mul_lt_mul_of_pos_left hd hp]
  have hh : u * ell d z = m*d/2 := div_mul_cancel₀ _ he.ne'
  refine ⟨u,hu,hh,?_⟩
  have hq : 0 ≤ ordinate m u := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (mul_nonneg hq he.le) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_abs,(bounds hu).2.2]
  have hs := congrArg (fun t : ℝ => t^2) hh
  linarith only [hs,congrArg (fun t : ℝ => (m:ℝ)^2*t) (ell_sq d z)]

lemma approximation (hm : 0 < m) (d z : ℝ) :
    ∃ (s : Family) (k : ℕ), k ≤ m ∧
      cost d z ≤ form m s k d z + cost d z/(m:ℝ)^2 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rcases le_or_gt (ell d z) |d| with he|he
  · rw [cost,max_eq_left he]
    rcases le_total 0 d with hd|hd
    · exact ⟨(false,true),0,Nat.zero_le _,by simp [form,dir,abs_of_nonneg hd]; positivity⟩
    · exact ⟨(false,false),0,Nat.zero_le _,by simp [form,dir,abs_of_nonpos hd]; exact div_nonneg (neg_nonneg.mpr hd) (sq_nonneg _)⟩
  obtain ⟨u,hu,hx,hy⟩ := normed_coordinate hm he
  obtain ⟨k,hk,hk'⟩ := near hu
  obtain ⟨s,hs⟩ : ∃ s : Bool, dir s*z = |z| := by
    rcases le_total 0 z with hz|hz
    · exact ⟨true,by simp [dir,abs_of_nonneg hz]⟩
    · exact ⟨false,by simp [dir,abs_of_nonpos hz]⟩
  refine ⟨(true,s),k,hk,?_⟩
  have hv := lip hp hu (node_bound hk) hk'
  have ha := pow_le_pow_left₀ (abs_nonneg _) hk' 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,one_pow] at ha hb
  have hdot : (m:ℝ)^2 ≤ node m k*u + ordinate m (node m k)*ordinate m u + 1 := by
    linarith only [ha,hb,(bounds hu).2.2,(bounds (node_bound hk)).2.2]
  simp only [cost,max_eq_right he.le,form,ite_true]
  rw [mul_assoc _ (dir s),hs]
  have hw := mul_le_mul_of_nonneg_right hdot (ell_nonneg d z)
  have hh := congrArg (fun t : ℝ => node m k*t) hx
  have hi := congrArg (fun t : ℝ => ordinate m (node m k)*t) hy
  field_simp
  linarith only [hw,hh,hi]

end Bic.Sector.Arc
