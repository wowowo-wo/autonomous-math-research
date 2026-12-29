import ComponentCosts.Subadditive
import Mathlib.Analysis.Subadditive

namespace ComponentCosts.Observations.Input

variable (P : Input 1) {μ : ℝ} (hμ : 1 ≤ μ) (K : Type) [Field K]

noncomputable def rate : ℝ :=
  sInf {t : ℝ | ∃ d : ℕ, 0 < d ∧ t = (P.cost hμ K d : ℝ) / d}

private theorem sub_cost : Subadditive (fun d => (P.cost hμ K d : ℝ)) := by
  intro d e
  dsimp only
  exact_mod_cast P.cost_add hμ K d e

private theorem lower_cost :
    BddBelow (Set.range fun d : ℕ => (P.cost hμ K d : ℝ) / d) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨d,rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem rate_eq : P.rate hμ K = (sub_cost P hμ K).lim := by
  rw [rate, Subadditive.lim]
  congr 1
  ext t
  constructor <;> rintro ⟨d,hd,eq⟩ <;> exact ⟨d,hd,eq.symm⟩

theorem cost_limit :
    Filter.Tendsto (fun d : ℕ => (P.cost hμ K d : ℝ) / d)
      Filter.atTop (nhds (P.rate hμ K)) := by
  rw [rate_eq]
  exact (sub_cost P hμ K).tendsto_lim (lower_cost P hμ K)

theorem rate_le {d : ℕ} (hd : 0 < d) :
    P.rate hμ K ≤ (P.cost hμ K d : ℝ) / d := by
  rw [rate_eq]
  exact (sub_cost P hμ K).lim_le_div (lower_cost P hμ K) hd.ne'

/-- Positive sizes attaining the limiting cost, with zero adjoined. -/
def attaining : AddSubmonoid ℕ where
  carrier := {d | d = 0 ∨ (P.cost hμ K d : ℝ) / d = P.rate hμ K}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro d e hd he
    rcases hd with rfl | hd
    · simpa only [zero_add] using he
    rcases he with rfl | he
    · rw [add_zero]; exact Or.inr hd
    by_cases dz : d = 0
    · exact Or.inr (by simpa [dz] using he)
    by_cases ez : e = 0
    · exact Or.inr (by simpa [ez] using hd)
    have hp := Nat.add_pos_left (Nat.pos_of_ne_zero dz) e
    refine Or.inr (le_antisymm ?_ (P.rate_le hμ K hp))
    apply (div_le_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < ↑(d+e))).mpr
    have dd := (div_eq_iff (Nat.cast_ne_zero.mpr dz : (d : ℝ) ≠ 0)).mp hd
    have ee := (div_eq_iff (Nat.cast_ne_zero.mpr ez : (e : ℝ) ≠ 0)).mp he
    rw [Nat.cast_add, mul_add, ← dd, ← ee]
    exact sub_cost P hμ K d e

theorem mem_attaining_iff {d : ℕ} (hd : 0 < d) :
    d ∈ P.attaining hμ K ↔ (P.cost hμ K d : ℝ) / d = P.rate hμ K :=
  or_iff_right hd.ne'

end ComponentCosts.Observations.Input
