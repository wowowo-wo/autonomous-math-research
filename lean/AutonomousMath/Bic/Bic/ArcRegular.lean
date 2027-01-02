import Bic.ArcDual

/-! # First and second differences of the sampled forms -/
noncomputable section
namespace Bic.Sector.Arc
variable {m k : ℕ}

def atPoint (m : ℕ) (s : Family) (k : ℕ) (v : Sector) := form m s k v.r v.x

lemma atPoint_bound (hm : 0 < m) (hk : k ≤ m) (s : Family) (v : Sector) :
    |atPoint m s k v| ≤ v.r := by
  have h : form m s k v.r v.x ≤ v.r := by
    simpa [gauge,o] using (form_le hm hk s (v.r-o.r) (v.x-o.x)).trans_eq (gauge_o v)
  have g : form m s k (-v.r) (-v.x) ≤ v.r :=
    (form_le hm hk s (-v.r) (-v.x)).trans_eq ((cost_neg _ _).trans
      (by simpa [gauge,o] using gauge_o v))
  have ht : form m s k (-v.r) (-v.x) = - form m s k v.r v.x := by
    unfold form; split <;> ring
  rw [ht] at g
  exact abs_le.mpr ⟨neg_le.mp g,h⟩

lemma first_diff (hm : 0 < m) (hk : k+1 ≤ m) (s : Family) (v : Sector) :
    |atPoint m s (k+1) v - atPoint m s k v| * m ≤ 2*v.r := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht := v.radial
  have hu := v.pos
  unfold atPoint form
  split
  · have hv := lip hp (node_bound hk) (node_bound (show k ≤ m by omega))
      (by rw [node_succ]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [← sub_div,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne']
    let δ := ordinate m (node m (k+1))-ordinate m (node m k)
    have hh : |δ * dir s.2 * v.x| ≤ v.x := by
      rw [abs_mul,abs_mul,dir_abs,mul_one,abs_of_nonneg hu]
      exact mul_le_of_le_one_left hu hv
    apply abs_le.mpr
    unfold δ at hh
    obtain ⟨h₁,h₂⟩ := abs_le.mp hh
    rw [node_succ] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,v.thin,ht]
  · rw [sub_self,abs_zero,zero_mul]; positivity

lemma second_diff (hm : 0 < m) (hk : k+2 ≤ m) (s : Family) (v : Sector) :
    |2*atPoint m s (k+1) v-atPoint m s k v-atPoint m s (k+2) v| * (m:ℝ)^2 ≤ 4*v.r := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht := v.radial
  have hu := v.pos
  unfold atPoint form
  split
  · have hv := second hp (node_bound (show k ≤ m by omega))
      (node_bound (show k+1 ≤ m by omega)) (node_bound hk) (node_succ _ _) (node_succ _ _)
    let δ := 2*ordinate m (node m (k+1))-ordinate m (node m k)-ordinate m (node m (k+2))
    have he : 2*(node m (k+1)*v.r/2 + ordinate m (node m (k+1))*dir s.2*v.x) -
        (node m k*v.r/2 + ordinate m (node m k)*dir s.2*v.x) -
        (node m (k+2)*v.r/2 + ordinate m (node m (k+2))*dir s.2*v.x) = δ*dir s.2*v.x := by
      unfold δ
      rw [node_succ _ (k+1),node_succ _ k]; ring
    rw [← mul_div_assoc,← sub_div,← sub_div,he,abs_div,abs_of_pos hp,
      abs_mul,abs_mul,dir_abs,mul_one,abs_of_nonneg hu,sq,← mul_assoc,div_mul_cancel₀ _ hp.ne']
    change |δ| * v.x * m ≤ 4*v.r
    change |δ| * m ≤ 4 at hv
    linarith only [mul_le_mul_of_nonneg_right hv hu,v.thin,hu]
  · rw [two_mul,add_sub_cancel_right,sub_self,abs_zero,zero_mul]; positivity

end Bic.Sector.Arc
