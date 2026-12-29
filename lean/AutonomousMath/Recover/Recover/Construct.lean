import Recover.ConstructCert
import Recover.LowerProbeTree

/-! # The lower bound on the family of grid metrics -/

namespace Recover.Grid

variable {h f p : ℕ}

theorem one_test : OneTest (d (h := h) (f := f) (p := p)) := test

theorem unit_gap : UnitGap (d (h := h) (f := f) (p := p)) := by
  intro u v i hi _
  exact separated fun he => hi (congrFun he i)

/-- Each table has a certificate with both orientations counted. -/
theorem small_certificate (hp : 1 ≤ p) (u : Secret h f p) :
    ∃ F, Symmetric F ∧ Cert (d u) F ∧
      F.card ≤ 18 * (Fintype.card (Label h f p) * f + f * p ^ 2 + Fintype.card (Label h f p)) :=
  ⟨queries u, symmetric u, cert u, card_queries hp u⟩

/-- The query bound for the unscaled tables. -/
theorem tree_bound {Ω : Type*} [Fintype Ω] (hp : 1 ≤ p) (w : Ω → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (T : Ω → ProbeTree (Label h f p))
    (ha : Reliable w (1/2) (fun t z => (T t).output (d z)) d) :
    ∃ u : Secret h f p, (h : ℝ) * h * f * (p - 1 : ℝ) / 6 ≤
      ∑ t, w t * ((T t).queries (d u) : ℝ) := by
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  simpa only [card_index, Fintype.card_fin, Nat.cast_mul] using
    ProbeTree.lower d unit_gap one_test w hw hw1 T ha

end Recover.Grid
