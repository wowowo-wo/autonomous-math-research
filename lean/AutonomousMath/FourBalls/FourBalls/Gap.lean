import FourBalls.Threshold
import FourBalls.Extract

/-! # Comparing arbitrary radii and equal radii -/


namespace FourBalls
noncomputable section


open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X}
  {p q r s h e L D : ℝ}

theorem tetrahedron (tri : Triple X h) (hh : 0 < h)
    (hs : 0 ≤ s) (room : 2*s+6*h ≤ total a b c d - pairing a b c d) :
    ∃ A B C D : X, Compatible A B C D (s+2*h) (s+2*h) (s+2*h) (s+2*h) ∧
      ∀ y, 6*s - 16*h ≤ sumDist A B C D y := by
  obtain ⟨z,g⟩ := near_total a b c d hh
  exact extract tri hh.le (total_le a b c d) g.le hs room

theorem pairing_gap (tri : Triple X h) (hh : 0 < h) (eq : Equal X e) (he : 0 ≤ e)
    (a b c d : X) : total a b c d - pairing a b c d ≤ 4*e + 30*h := by
  let t := (total a b c d - pairing a b c d)/2 - 3*h
  rcases le_total t 0 with g|g
  · unfold t at g
    linarith
  obtain ⟨A,B,C,D,v,l⟩ := tetrahedron tri hh g (a := a) (b := b) (c := c) (d := d)
    (by unfold t;linarith)
  obtain ⟨y,m⟩ := eq A B C D _ v
  have q := l y
  unfold sumDist at q
  have small : 2*t ≤ 4*e+24*h := by linarith only [q,m.xa,m.xb,m.xc,m.xd]
  unfold t at small
  linarith

theorem equal_to_four (tri : Triple X h) (hh : 0 < h) (eq : Equal X e) (he : 0 ≤ e)
    {u : ℝ} (large : e + 21/2*h < u) : Four X u := by
  intro a b c d p q r s v
  apply better
  apply lt_of_le_of_lt (median_upper tri hh.le v)
  rw [← lt_sub_iff_add_lt,max_lt_iff]
  have g := pairing_gap tri hh eq he a b c d
  constructor <;> linarith [v.pairing_le]

theorem threshold_limit {P : ℝ → Prop} (nn : 0 ≤ e)
    (lim : ∀ u > e, P u) : threshold P ≤ ENNReal.ofReal e := by
  have fin : threshold P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (threshold_le (by linarith : 0 ≤ e+1) (lim (e+1) (by linarith)))
  rw [← ENNReal.toReal_le_toReal fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal nn]
  apply le_of_forall_pos_le_add
  intro δ hd
  have n : 0 ≤ e+δ := by linarith
  have q := threshold_le n (lim _ (by linarith))
  simpa only [ENNReal.toReal_ofReal n] using ENNReal.toReal_mono ENNReal.ofReal_ne_top q

theorem four_le_equal (X : Type*) [PseudoMetricSpace X] :
    D₄ X ≤ E₄ X + 21/2 * D₃ X := by
  by_cases fe : E₄ X = ⊤
  · simp [fe]
  by_cases ft : D₃ X = ⊤
  · simp [ft]
  have n : 0 ≤ (E₄ X).toReal := ENNReal.toReal_nonneg
  have m : 0 ≤ (D₃ X).toReal := ENNReal.toReal_nonneg
  have rhs : E₄ X + 21/2 * D₃ X =
      ENNReal.ofReal ((E₄ X).toReal + 21/2 * (D₃ X).toReal) := by
    rw [ENNReal.ofReal_add n (by positivity),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_toReal fe,ENNReal.ofReal_toReal ft]
    norm_num
  rw [rhs]
  apply threshold_limit (by positivity)
  intro u hu
  let δ := (u - ((E₄ X).toReal + 21/2 * (D₃ X).toReal))/12
  have hδ : 0 < δ := by unfold δ;linarith
  obtain ⟨e,he,eq,g⟩ := threshold_near (P := Equal X) fe hδ
  change e < (E₄ X).toReal + δ at g
  have hh : (D₃ X).toReal < (D₃ X).toReal + δ := by linarith
  apply equal_to_four (triples ft hh) (by linarith) eq he
  unfold δ at *
  linarith

end
end FourBalls
