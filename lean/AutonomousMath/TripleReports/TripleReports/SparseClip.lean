import TripleReports.Anchors
import TripleReports.Calibration

/-! Clipping preserves a multiplicative estimate. This yields a sparse
estimator that is optimal once the full and clipped factors coincide. -/
namespace TripleReports

variable {V : Type} [Fintype V] {d e : ArrayOn V} {A : ℝ}

theorem cap_bound (hn : 5 ≤ Fintype.card V) (ha : 1 ≤ A)
    (hd : IsMetric d) (he : IsMetric e) (le : ∀ x y, d x y ≤ A*e x y)
    (x : V) : cap d x ≤ A*cap e x := by
  have pa := zero_lt_one.trans_le ha
  apply (div_le_iff₀' pa).mp
  apply (le_cap hn he.nonneg x _).mpr
  have big := (le_cap hn hd.nonneg x (cap d x)).mp le_rfl
  have inc : long d (cap d x) ≤ long e (cap d x/A) := by
    intro i j edge
    exact ⟨edge.1,(div_le_iff₀' pa).mpr (edge.2.1.trans (le _ _)),
      (div_le_iff₀' pa).mpr (edge.2.2.trans (le _ _))⟩
  exact Nat.le_trans big (component_size_le fun _ z => z.mono inc)

theorem clip_bound (hn : 5 ≤ Fintype.card V) (ha : 1 ≤ A)
    (hd : IsMetric d) (he : IsMetric e) (le : ∀ x y, d x y ≤ A*e x y)
    (x y : V) : clip d x y ≤ A*clip e x y := by
  have p := zero_le_one.trans ha
  unfold clip
  rw [mul_min_of_nonneg _ _ p,mul_min_of_nonneg _ _ p]
  exact min_le_min (le x y) (min_le_min (cap_bound hn ha hd he le x)
    (cap_bound hn ha hd he le y))

theorem optimum_eq (branch : fullFactor (A^2) ≤ (A^2)^5) :
    optimum clipFactor A = optimum fullFactor A := by
  unfold optimum clipFactor
  rw [← sq A,min_eq_right branch]

namespace Anchors

theorem sparse_clip (hn : 5 ≤ Fintype.card V) :
    ∃ H : Finset V, H.card = 5 ∧ Fintype.card (Slot H) = 15 * Fintype.card V ^ 2 ∧
      ∃ D : Data H → ArrayOn V, (∀ U, IsMetric (D U)) ∧
      ∀ U A, 1 ≤ A → fullFactor (A^2) ≤ (A^2)^5 → ∀ d, IsMetric d → Recorded H A d U →
        ∀ x y, Near (optimum clipFactor A) (clip d x y) (D U x y) := by
  obtain ⟨H,s,c,D,h,b⟩ := sparse_recovery hn
  refine ⟨H,s,c,fun u => clip (D u),fun u => clip_metric hn (h u),?_⟩
  intro U r hr high d hd p x y
  rw [optimum_eq high]
  have g := b U r hr d hd p
  have hl := one_le_optimum_full hr
  exact ⟨clip_bound hn hl hd (h U) (fun i j => (g i j).1) x y,
    clip_bound hn hl (h U) hd (fun i j => (g i j).2) x y⟩

end Anchors
end TripleReports
