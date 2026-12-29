import FourBalls.Diameter
import FourBalls.Threshold
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Supremal radius-to-diameter ratios above a scale -/


namespace FourBalls
noncomputable section


open Filter Topology
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X}
  {p q r s h e L D : ℝ}


def Unbounded (X : Type*) [PseudoMetricSpace X] := ∀ r : ℝ, ∃ a b : X, r ≤ dist a b

def ratios (X : Type*) [PseudoMetricSpace X] (t : ℝ) : Set ℝ :=
  {w | ∃ a b c d : X, t ≤ diam a b c d ∧ w = radius a b c d / diam a b c d}

def jung (X : Type*) [PseudoMetricSpace X] (t : ℝ) := sSup (ratios X t)

theorem ratios_live (unb : Unbounded X) (t : ℝ) : (ratios X t).Nonempty := by
  obtain ⟨a,b,l⟩ := unb t
  exact ⟨_,a,b,b,b,l.trans (diam_le.mp (le_refl (diam a b b b))).1,rfl⟩

theorem le_jung {t : ℝ} (pos : 0 < t) (high : t ≤ diam a b c d) :
    radius a b c d / diam a b c d ≤ jung X t := by
  refine le_csSup (show BddAbove (ratios X t) from ?_) ⟨a,b,c,d,high,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨i,j,k,l,g,rfl⟩
  exact div_le_one_of_le₀ (radius_between i j k l).2 (pos.le.trans g)

theorem half_le_jung (unb : Unbounded X) {t : ℝ} (pos : 0 < t) : 1/2 ≤ jung X t := by
  obtain ⟨_,a,b,c,d,g,_⟩ := ratios_live unb t
  apply le_trans _ (le_jung pos g)
  rw [le_div_iff₀ (pos.trans_le g)]
  linarith [(radius_between a b c d).1]

theorem jung_bound (unb : Unbounded X) (u K : ℝ)
    (upper : ∀ a b c d : X, radius a b c d ≤ u * diam a b c d + K)
    (v : ℝ) (lt : u < v) : ∀ᶠ t in atTop, jung X t < v := by
  let δ := (v-u)/2
  have hp : 0 < δ := by unfold δ;linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (K/δ)] with t ht big
  have below : u+δ < v := by unfold δ;linarith
  refine lt_of_le_of_lt (csSup_le (ratios_live unb t) ?_) below
  rintro _ ⟨a,b,c,d,g,rfl⟩
  rw [div_le_iff₀ (ht.trans_le g)]
  have l := (div_le_iff₀ hp).mp (big.trans g)
  linarith [upper a b c d]

end
end FourBalls
