import TripleReports.Basic
import TripleReports.Cap
import TripleReports.Five

/-!
# Comparing two metrics from their triple reports

The full metric estimate uses three labels outside the chosen pair and
two applications of the median comparison. For the clipped estimate the
same comparison also controls large components. Five successive graph
comparisons give a second estimate that is stronger near factor one.
-/

namespace TripleReports

variable {V : Type} {d e : V → V → ℝ} {R : ℝ} {x y z u : V}

private theorem median_bound {a b c t : ℝ} (ha : a ≤ t) (hb : b ≤ t) :
    middle a b c ≤ t :=
  max_le ((min_le_left _ _).trans ha)
    (max_le ((min_le_left _ _).trans ha) ((min_le_left _ _).trans hb))

/-- Suppose two other vertices are close to the same endpoint in the first
metric. At least one is also close in the second metric. -/
private theorem shared_endpoint (hr : 1 ≤ R) (hd : IsMetric d) (he : IsMetric e)
    (h : Agree R d e) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xu : x ≠ u) (yu : y ≠ u) (zu : z ≠ u)
    (loz : d x z ≤ R * e x y) (lou : d x u ≤ R * e x y) :
    d x y ≤ fullFactor R * e x y := by
  have nonneg := le_trans zero_le_one hr
  have med : middle (e x z) (e x u) (e z u) ≤ R ^ 2 * e x y := by
    rw [pow_two, mul_assoc]
    exact (h x z u xz xu zu).2.2.trans (mul_le_mul_of_nonneg_left (median_bound loz lou) nonneg)
  have one : e x z ≤ R ^ 2 * e x y ∨ e x u ≤ R ^ 2 * e x y :=
    min_le_iff.mp ((le_max_left _ _).trans med)
  have finish (w : V) (xw : x ≠ w) (yw : y ≠ w) (lo : d x w ≤ R * e x y)
      (close : e x w ≤ R ^ 2 * e x y) : d x y ≤ fullFactor R * e x y := by
    have small : e x y ≤ R ^ 2 * e x y := le_mul_of_one_le_left (he.nonneg x y) (one_le_pow₀ hr)
    have med' : middle (d x y) (d x w) (d y w) ≤ R ^ 3 * e x y := by
      rw [pow_succ' R 2, mul_assoc]
      exact (h x y w xy xw yw).2.1.trans
        (mul_le_mul_of_nonneg_left (median_bound small close) nonneg)
    have sides : d x y ≤ R ^ 3 * e x y ∨ d y w ≤ R ^ 3 * e x y :=
      min_le_iff.mp ((le_max_left _ _).trans ((le_max_right _ _).trans med'))
    rw [fullFactor, add_mul]
    rcases sides with bound | bound
    · exact bound.trans (le_add_of_nonneg_right (mul_nonneg nonneg (he.nonneg x y)))
    · rw [add_comm]
      exact (hd.triangle x w y).trans (add_le_add lo ((hd.symm w y).le.trans bound))
  rcases one with low | low
  · exact finish z xz yz loz low
  · exact finish u xu yu lou low

variable [Fintype V]

private theorem extra_label (hn : 5 ≤ Fintype.card V) (a b c d : V) :
    ∃ v, a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ d ≠ v := by
  classical
  have small : ({a, b, c, d} : Finset V).card < (Finset.univ : Finset V).card := by
    have h₁ := Finset.card_insert_le a ({b, c, d} : Finset V)
    have h₂ := Finset.card_insert_le b ({c, d} : Finset V)
    have h₃ := Finset.card_insert_le c ({d} : Finset V)
    rw [Finset.card_singleton] at h₃
    rw [Finset.card_univ]
    omega
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  exact ⟨v, Ne.symm hv.1, Ne.symm hv.2.1, Ne.symm hv.2.2.1, Ne.symm hv.2.2.2⟩

private theorem shared_pair (hn : 5 ≤ Fintype.card V) {P Q : V → Prop}
    (choices : ∀ z, x ≠ z → y ≠ z → P z ∨ Q z) :
    ∃ z u, x ≠ z ∧ y ≠ z ∧ x ≠ u ∧ y ≠ u ∧ z ≠ u ∧ ((P z ∧ P u) ∨ (Q z ∧ Q u)) := by
  obtain ⟨z, xz, yz, _, _⟩ := extra_label hn x y x y
  obtain ⟨u, xu, yu, zu, _⟩ := extra_label hn x y z z
  obtain ⟨v, xv, yv, zv, uv⟩ := extra_label hn x y z u
  have hz := choices z xz yz
  have hu := choices u xu yu
  have hv := choices v xv yv
  by_cases zu' : (P z ∧ P u) ∨ (Q z ∧ Q u)
  · exact ⟨z, u, xz, yz, xu, yu, zu, zu'⟩
  by_cases zv' : (P z ∧ P v) ∨ (Q z ∧ Q v)
  · exact ⟨z, v, xz, yz, xv, yv, zv, zv'⟩
  exact ⟨u, v, xu, yu, xv, yv, uv, by grind only⟩

/-- Multiplicative comparison for the full metric. -/
theorem full_comparison (hn : 5 ≤ Fintype.card V) (hr : 1 ≤ R)
    (hd : IsMetric d) (he : IsMetric e) (h : Agree R d e) (x y : V) :
    d x y ≤ fullFactor R * e x y := by
  by_cases xy : x = y
  · rw [xy, hd.refl, he.refl, mul_zero]
  have nonneg := le_trans zero_le_one hr
  by_cases small : d x y ≤ R * e x y
  · exact small.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (pow_nonneg nonneg 3)) (he.nonneg x y))
  have choices (z : V) (xz : x ≠ z) (yz : y ≠ z) :
      d x z ≤ R * e x y ∨ d y z ≤ R * e x y := by
    have low : first (d x y) (d x z) (d y z) ≤ R * e x y :=
      (h x y z xy xz yz).1.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) nonneg)
    exact min_le_iff.mp ((min_le_iff.mp low).resolve_left small)
  obtain ⟨z, u, xz, yz, xu, yu, zu, side⟩ := shared_pair hn choices
  rcases side with ⟨loz, lou⟩ | ⟨loz, lou⟩
  · exact shared_endpoint hr hd he h xy xz yz xu yu zu loz lou
  · rw [hd.symm x y, he.symm x y]
    rw [he.symm x y] at loz lou
    exact shared_endpoint hr hd he h (Ne.symm xy) yz xz yu xu zu loz lou

omit [Fintype V] in
private theorem reverse_reports (h : Agree R d e) : Agree R e d := by
  intro x y z xy xz yz
  obtain ⟨⟨a, b⟩, ⟨c, f⟩⟩ := h x y z xy xz yz
  exact ⟨⟨b, a⟩, ⟨f, c⟩⟩

omit [Fintype V] in
private theorem long_edge (he : IsMetric e) {t : ℝ} (ne : x ≠ y) (lo : t ≤ e x y) :
    (long e t).Adj x y :=
  ⟨ne, lo, lo.trans_eq (he.symm x y)⟩

omit [Fintype V] in
/-- The median compares connected triples, and the smallest entry compares triangles. -/
theorem report_step (hr : 1 ≤ R) (he : IsMetric e) (h : Agree R d e) (s : ℝ) :
    Step (long d (R * s)) (long e s) := by
  have pos := lt_of_lt_of_le zero_lt_one hr
  constructor
  · intro x y z yz xy xz
    have lower : R * s ≤ middle (d x y) (d x z) (d y z) :=
      (le_min xy.2.1 xz.2.1).trans (le_max_left _ _)
    have med := le_of_mul_le_mul_left (lower.trans (h x y z xy.1 xz.1 yz).2.1) pos
    simp only [middle, le_max_iff, le_min_iff] at med
    rcases med with ⟨a, b⟩ | ⟨a, c⟩ | ⟨b, c⟩
    · exact .inl ⟨long_edge he xy.1 a, long_edge he xz.1 b⟩
    · exact .inr (.inl ⟨long_edge he xy.1 a, long_edge he yz c⟩)
    · exact .inr (.inr ⟨long_edge he xz.1 b, long_edge he yz c⟩)
  · intro x y z xy xz yz
    have lower : R * s ≤ first (d x y) (d x z) (d y z) :=
      le_min xy.2.1 (le_min xz.2.1 yz.2.1)
    have low := le_of_mul_le_mul_left (lower.trans (h x y z xy.1 xz.1 yz.1).1.1) pos
    exact long_edge he xy.1 (low.trans (min_le_left _ _))

/-- Large components survive one comparison, hence their caps differ by at most `R`. -/
theorem cap_comparison (hn : 5 ≤ Fintype.card V) (hr : 1 ≤ R)
    (hd : IsMetric d) (he : IsMetric e) (h : Agree R d e) (x : V) :
    cap d x ≤ R * cap e x := by
  have pos := lt_of_lt_of_le zero_lt_one hr
  rw [← div_le_iff₀' pos, le_cap hn he.nonneg]
  have step := report_step hr he h (cap d x / R)
  rw [mul_div_cancel₀ _ pos.ne'] at step
  have big := (le_cap hn hd.nonneg x (cap d x)).mp le_rfl
  exact Nat.le_trans big (component_size_le (step.large big))

omit [Fintype V] in
private theorem power_step (hr : 1 ≤ R) (he : IsMetric e) (h : Agree R d e) (s : ℝ) (n : ℕ) :
    Step (long d (R ^ (n + 1) * s)) (long e (R ^ n * s)) := by
  rw [pow_succ', mul_assoc]
  exact report_step hr he h _

/-- Alternating the two metrics five times transports the clipped edge. -/
private theorem edge_power (hn : 5 ≤ Fintype.card V) (hr : 1 ≤ R)
    (hd : IsMetric d) (he : IsMetric e) (h : Agree R d e) (x y : V) :
    clip d x y ≤ R ^ 5 * e x y := by
  by_cases eq : x = y
  · rw [eq, clip_self hn hd.nonneg hd.refl, he.refl, mul_zero]
  have pos := pow_pos (lt_of_lt_of_le zero_lt_one hr) 5
  rw [← div_le_iff₀' pos]
  let s := clip d x y / R ^ 5
  have low : 0 ≤ s := div_nonneg (clip_nonneg hn hd.nonneg x y) pos.le
  have top : R ^ 5 * s = clip d x y := mul_div_cancel₀ _ pos.ne'
  have inc (g : V → V → ℝ) (n m : ℕ) (nm : n ≤ m) :
      long g (R ^ m * s) ≤ long g (R ^ n * s) :=
    long_anti g (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr nm) low)
  have edge := long_edge hd eq (top.le.trans (clip_le d x y))
  have big := (le_cap hn hd.nonneg x _).mp (top.le.trans (clip_le_cap_left d x y))
  have forward := power_step hr he h s
  have backward := power_step hr hd (reverse_reports h) s
  have last := five (forward 4) (backward 3) (forward 2) (backward 1) (forward 0)
    (inc d 3 5 (by decide)) (inc e 2 4 (by decide))
    (inc d 1 3 (by decide)) (inc e 0 2 (by decide)) edge big
  have bound : R ^ 0 * s ≤ e x y := last.2.1
  simpa only [pow_zero, one_mul] using bound

/-- The clipped metric obeys both the fifth-power bound and the full metric bound. -/
theorem clip_comparison (hn : 5 ≤ Fintype.card V) (hr : 1 ≤ R)
    (hd : IsMetric d) (he : IsMetric e) (h : Agree R d e) (x y : V) :
    clip d x y ≤ clipFactor R * clip e x y := by
  have nonneg := le_trans zero_le_one hr
  have cut {K : ℝ} (kr : R ≤ K) (edge : clip d x y ≤ K * e x y) :
      clip d x y ≤ K * clip e x y := by
    rw [clip_left hn he.nonneg he.symm, mul_min_of_nonneg _ _ (nonneg.trans kr)]
    have bound := (cap_comparison hn hr hd he h x).trans
      (mul_le_mul_of_nonneg_right kr (cap_nonneg hn he.nonneg x))
    exact le_min edge ((clip_le_cap_left d x y).trans bound)
  rw [clipFactor, min_mul_of_nonneg _ _ (clip_nonneg hn he.nonneg x y)]
  apply le_min
  · have kr : R ≤ R ^ 5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hr (show 1 ≤ 5 by decide)
    exact cut kr (edge_power hn hr hd he h x y)
  · have kr : R ≤ fullFactor R := le_add_of_nonneg_left (pow_nonneg nonneg 3)
    exact cut kr ((clip_le d x y).trans (full_comparison hn hr hd he h x y))

end TripleReports
