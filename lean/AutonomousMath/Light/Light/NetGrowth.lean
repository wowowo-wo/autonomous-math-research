import Light.NetCount
import Light.TwinSystem

namespace Light.Twin
open Set

variable (M : ℕ → ℕ)

theorem width_bound (j : ℕ) : (plan M j).w + 2 ≤ 2^(j+4) := by
  unfold plan
  split
  · obtain ⟨h,h',_⟩ := (tree (j/2+3)).property
    have he := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show j/2+3 ≤ j+3 by omega)
    have hp : 0 < (2:ℕ)^(j+3) := by positivity
    rw [show j+4 = j+3+1 by omega,pow_succ 2 (j+3)]
    omega
  change 0 + 2 ≤ _
  exact pow_one 2 ▸ pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ j+4 by omega)

theorem length_bound (j : ℕ) :
    ((edges (plan M) j).ncard : ℝ) * d (plan M) j ≤ 2^((j+4)^2) := by
  induction j with
  | zero => norm_num [edges,d]
  | succ j ih =>
    have h : ((plan M j).w : ℝ) + 2 ≤ 2^(j+4) := by exact_mod_cast width_bound M j
    refine (length_step (plan M) j).trans ?_
    calc
      _ ≤ (2 : ℝ)^((j+4)^2) * 2^(j+4) := mul_le_mul ih h (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem mesh_le_one (p : Plan) (j : ℕ) : d p j ≤ 1 := by
  induction j with
  | zero => simp [d]
  | succ j ih => linarith [shrink p j,dp p (j+1)]

/-- The estimate survives any increase in the subdivision counts. -/
def Rapid (M : ℕ → ℕ) := ∀ k, 2^((k+4)^4) ≤ M k + 1
def quartic (k : ℕ) : ℕ := 2^((k+4)^4) - 1

theorem rapid_quartic : Rapid quartic := by
  intro k
  unfold quartic
  omega

theorem mesh_bound (h : Rapid M) (k : ℕ) :
    d (plan M) (2*k+2) ≤ ((2 : ℝ)^((k+4)^4))⁻¹ := by
  have hk : (2:ℝ)^((k+4)^4) ≤ (M k:ℝ) + 1 := by exact_mod_cast h k
  rw [show 2*k+2 = 2*k+1+1 by omega,d,odd_stage]
  change d (plan M) (2*k+1) / (2 * ((M k + 1 : ℕ) : ℝ)) ≤ _
  rw [Nat.cast_add,Nat.cast_one,← one_div]
  exact div_le_div₀ zero_le_one (mesh_le_one _ _) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (M k)])

theorem scale_exponents (k : ℕ) :
    ((2*k+2+4)^2)*(k+1) ≤ (k+4)^4 := by
  nlinarith [Nat.zero_le (k^4),Nat.zero_le (k^3),Nat.zero_le (k^2)]
end Light.Twin
