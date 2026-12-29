import FourBalls.ConeSpace

/-! # Distance functions with moving origins in a cone -/

namespace FourBalls.Cone
noncomputable section
open Filter Topology

variable {X : Type*} [PseudoMetricSpace X] {D : ConeData X}

/-- Relative distances to a terminal need only remain bounded at the basepoint. -/
structure Terminal (D : ConeData X) (offset : ℕ → ℝ) where
  atStep : ℕ → X
  bounded : ∃ K : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ),
    |(dist (D.base n) (atStep n) - offset n) / D.scale n| ≤ K

namespace Terminal
variable {offset : ℕ → ℝ} (t : Terminal D offset)

def term (p : Cone D) (n : ℕ) : ℝ :=
  (dist (p.seq n) (t.atStep n) - offset n) / D.scale n

def value (p : Cone D) : ℝ := limUnder (D.ultra : Filter ℕ) (t.term p)

private theorem estimate (p q : X) (n : ℕ) :
    |((dist p (t.atStep n) - offset n) / D.scale n -
      (dist q (t.atStep n) - offset n) / D.scale n)| ≤ dist p q / D.scale n := by
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (D.pos n)]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le ..) (D.pos n).le

theorem limit (p : Cone D) :
    Tendsto (t.term p) (D.ultra : Filter ℕ) (𝓝 (t.value p)) := by
  obtain ⟨K,hk⟩ := t.bounded
  obtain ⟨C,hc⟩ := p.bound
  apply ultra_limit (C := C + K)
  filter_upwards [hk,hc] with n ha hb
  have e := t.estimate (p.seq n) (D.base n) n
  rw [abs_le] at ha e ⊢
  unfold term
  constructor <;> linarith

theorem lip (p q : Cone D) : |t.value p - t.value q| ≤ dist p q :=
  le_of_tendsto_of_tendsto ((t.limit p).sub (t.limit q)).abs (p.dist_limit q)
    (Eventually.of_forall fun n => t.estimate _ _ n)

end Terminal

end
end FourBalls.Cone
