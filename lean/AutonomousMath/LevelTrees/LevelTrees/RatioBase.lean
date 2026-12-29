import LevelTrees.Net

/-! # The length ratio for one expansion -/

namespace LevelTrees
noncomputable section

def base (h : ℕ) : ℝ := (h:ℝ)^2 + 2*h - 1

theorem base_gt_one {h : ℕ} (hh : 4 ≤ h) : 1 < base h := by
  unfold base
  have h4 : (4:ℝ) ≤ h := by exact_mod_cast hh
  nlinarith

theorem base_ge_one {h : ℕ} (hh : 1 ≤ h) : 1 ≤ base h := by
  unfold base
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  nlinarith

end
end LevelTrees
