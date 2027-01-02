import Bic.Sector
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Sampling the curved portions of the dual sphere -/
noncomputable section
namespace Bic.Sector.Arc

def ordinate (m t : ℝ) := Real.sqrt (m^2-t^2)
def node (m : ℝ) (k : ℕ) := (k:ℝ)-m/2

variable {m u v : ℝ}

lemma bounds (hu : |u| ≤ m/2) :
    m/2 ≤ ordinate m u ∧ ordinate m u ≤ m ∧ (ordinate m u)^2 = m^2-u^2 := by
  have hm : 0 ≤ m := by linarith [abs_nonneg u]
  have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hs
  have h : (ordinate m u)^2 = m^2-u^2 :=
    Real.sq_sqrt (by linarith only [hs,sq_nonneg m])
  have hp : 0 ≤ ordinate m u := Real.sqrt_nonneg _
  exact ⟨(sq_le_sq₀ (by positivity) hp).mp (by linarith only [hs,h,sq_nonneg m]),
    (sq_le_sq₀ hp hm).mp (by linarith only [h,sq_nonneg u]),h⟩

lemma lip (hm : 0 < m) (hu : |u| ≤ m/2) (hv : |v| ≤ m/2) (hd : |u-v| ≤ 1) :
    |ordinate m u-ordinate m v| ≤ 1 := by
  obtain ⟨hl,_,hs⟩ := bounds hu
  obtain ⟨hr,_,ht⟩ := bounds hv
  have hp : 0 < ordinate m u + ordinate m v := by linarith
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,show (ordinate m u-ordinate m v)*(ordinate m u+ordinate m v)
    = -(u-v)*(u+v) by linarith only [hs,ht],abs_mul,abs_neg,abs_of_pos hp]
  have hw := (abs_add_le u v).trans (add_le_add hu hv)
  exact mul_le_mul hd (by linarith only [hw,hl,hr]) (abs_nonneg _) one_pos.le

lemma second {w : ℝ} (hm : 0 < m) (hu : |u| ≤ m/2) (hv : |v| ≤ m/2)
    (hw : |w| ≤ m/2) (h₁ : v = u+1) (h₂ : w = v+1) :
    |2*ordinate m v-ordinate m u-ordinate m w| * m ≤ 4 := by
  subst w v
  have h₁ := lip hm hu hv (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₂ := lip hm hw hv (abs_le.mpr ⟨by linarith,by linarith⟩)
  let a := ordinate m u
  let b := ordinate m (u+1)
  let c := ordinate m (u+1+1)
  have hs : 2*b*(2*b-a-c) = 2+(a-b)^2+(c-b)^2 := by
    unfold a b c
    linarith only [(bounds hu).2.2,(bounds hv).2.2,(bounds hw).2.2]
  have hp : m ≤ 2*b := by unfold b; linarith only [(bounds hv).1]
  have hn : 0 ≤ 2*b-a-c := by
    apply nonneg_of_mul_nonneg_right _ (hm.trans_le hp)
    rw [hs]; positivity
  have ha : (a-b)^2 ≤ 1 := by simpa [a,b] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hc : (c-b)^2 ≤ 1 := by simpa [c,b] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [abs_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left hp hn).trans (by linarith only [ha,hc,hs])

lemma node_bound {m k : ℕ} (hk : k ≤ m) : |node m k| ≤ (m:ℝ)/2 := by
  unfold node
  have hh : (k:ℝ) ≤ m := by exact_mod_cast hk
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) k],by linarith⟩

lemma node_succ (m : ℝ) (k : ℕ) : node m (k+1) = node m k + 1 := by
  unfold node; push_cast; ring

lemma near {m : ℕ} (hu : |u| ≤ (m:ℝ)/2) :
    ∃ k : ℕ, k ≤ m ∧ |u-node m k| ≤ 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  let k := ⌊u+(m:ℝ)/2⌋₊
  have hk : (k:ℝ) ≤ u+(m:ℝ)/2 := Nat.floor_le (by linarith)
  have hl' : u+(m:ℝ)/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,?_,?_⟩
  · exact_mod_cast (by linarith : (k:ℝ) ≤ m)
  · unfold node; exact abs_le.mpr ⟨by linarith,by linarith⟩

end Bic.Sector.Arc
