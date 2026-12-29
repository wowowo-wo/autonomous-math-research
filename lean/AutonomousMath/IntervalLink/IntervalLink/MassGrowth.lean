import IntervalLink.MassBase

/-!
# Growth when an interval acquires a required edge

Before its endpoints meet, the two components have disjoint thickened
neighborhoods. The endpoint with smaller mass gains a factor of at least
`1 + exp (-1)` when its interval reaches the other endpoint.
-/

open Finset Real
namespace IntervalLink.Mass

variable {V : Type*} {d : V → V → ℝ} {t : ℝ} {x y : V}

/-- Subdivide the exponent to get a rational lower bound for the gain. -/
private theorem log_gain : 31 / 100 ≤ log (1 + exp (-1)) := by
  have h₁ : ((63 : ℝ) / 64)^64 ≤ exp (-1) := by
    have ok : (63 : ℝ) / 64 ≤ exp (-(1 / 64)) := by
      linarith only [add_one_le_exp (-(1 / 64))]
    have h := pow_le_pow_left₀ (by norm_num) ok 64
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have h₂ : ((6369 : ℝ) / 6400)^64 ≤ exp (-(31 / 100)) := by
    have ok : (6369 : ℝ) / 6400 ≤ exp (-(31 / 6400)) := by
      linarith only [add_one_le_exp (-(31 / 6400))]
    have h := pow_le_pow_left₀ (by norm_num) ok 64
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  apply (le_log_iff_exp_le (by positivity)).mpr
  have h : 1 ≤ (1 + exp (-1)) * exp (-(31 / 100)) := by
    refine le_trans ?_ (mul_le_mul (add_le_add_right h₁ 1) h₂ (by positivity) (by positivity))
    norm_num
  have e := mul_le_mul_of_nonneg_right h (exp_pos (31 / 100)).le
  rw [one_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at e
  exact e

private theorem weight_compare (hd : Metric d) (ht : 0 < t) (he : d x y ≤ t) (z : V) :
    exp (-1) * weight d t y z ≤ weight d t x z := by
  have h := div_le_div_of_nonneg_right
    ((hd.tri x y z).trans (add_le_add_left he (d y z))) ht.le
  rw [add_div, div_self ht.ne'] at h
  unfold weight
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith only [h]

variable [LinearOrder V]

def span (x y : V) := Set.Icc (min x y) (max x y)

def prior (x y : V) := {z | z ∈ span x y ∧ z ≠ y}

theorem span_swap (x y : V) : span y x = span x y := by
  rw [span, span, min_comm y x, max_comm y x]

theorem span_left (x y : V) : x ∈ span x y := ⟨min_le_left _ _, le_max_left _ _⟩

theorem span_right (x y : V) : y ∈ span x y := ⟨min_le_right _ _, le_max_right _ _⟩

theorem prior_self (h : x ≠ y) : x ∈ prior x y := ⟨span_left _ _, h⟩

theorem prior_sub (x y : V) : prior x y ⊆ span x y := fun _ hz => hz.1

theorem prior_other (x y : V) : prior y x ⊆ span x y := by
  rw [← span_swap x y]
  exact prior_sub _ _

variable [Fintype V]

/-- At this scale, adding `y` earns a charge at `x` if the logarithmic
mass increases by at least `31/100`. -/
def Paid (d : V → V → ℝ) (t : ℝ) (x y : V) : Prop :=
  score d t (prior x y) x + 31 / 100 ≤ score d t (span x y) x

private theorem gain (hd : Metric d) (ht : 0 < t) (he : d x y ≤ t)
    (sep : Disjoint (near d t (prior x y) x) (near d t (prior y x) y)) :
    mass d t (prior x y) x + exp (-1) * mass d t (prior y x) y ≤
      mass d t (span x y) x := by
  have sub : near d t (prior y x) y ⊆ near d t (span x y) x := by
    intro z hz
    obtain ⟨a, ⟨ha, link⟩, da⟩ := mem_near.mp (near_mono (prior_other x y) hz)
    refine mem_near.mpr ⟨a, ⟨ha, ?_⟩, da⟩
    intro c hc
    exact (hc x (span_left _ _) y (span_right _ _) he).trans (link c hc)
  unfold mass
  rw [mul_sum]
  refine le_trans (add_le_add le_rfl (sum_le_sum fun z _ => weight_compare hd ht he z)) ?_
  rw [← sum_union sep]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (near_mono (prior_sub _ _)) sub)
    (fun _ _ _ => (exp_pos _).le)

private theorem paid_of_le (hd : Metric d) (ht : 0 < t) (hxy : x ≠ y) (he : d x y ≤ t)
    (sep : Disjoint (near d t (prior x y) x) (near d t (prior y x) y))
    (le : mass d t (prior x y) x ≤ mass d t (prior y x) y) : Paid d t x y := by
  have h := gain hd ht he sep
  have m := mul_le_mul_of_nonneg_left le (exp_pos (-1)).le
  have growth : mass d t (prior x y) x * (1 + exp (-1)) ≤ mass d t (span x y) x := by
    linarith only [m, h]
  have pos := mass_pos hd ht (prior_self hxy)
  have loggrowth := Real.log_le_log (mul_pos pos (by positivity)) growth
  rw [Real.log_mul pos.ne' (by positivity)] at loggrowth
  exact (add_le_add_right log_gain _).trans loggrowth

/-- A binary cut separates the endpoints in both shorter intervals.
If no pair of distance at most `t/5` crosses it, the two neighborhoods
are disjoint, so one endpoint earns a charge. -/
theorem paid_of_cut (hd : Metric d) (ht : 0 < t) (hxy : x ≠ y) (he : d x y ≤ t)
    {c : V → Prop} (diff : ¬ (c x ↔ c y)) (left : Stable d t (prior x y) c)
    (right : Stable d t (prior y x) c) (close : Stable d (t / 5) (span x y) c) :
    Paid d t x y ∨ Paid d t y x := by
  have sep : Disjoint (near d t (prior x y) x) (near d t (prior y x) y) := by
    refine disjoint_left.mpr ?_
    intro z hx hy
    obtain ⟨a, ⟨ha, la⟩, da⟩ := mem_near.mp hx
    obtain ⟨b, ⟨hb, lb⟩, db⟩ := mem_near.mp hy
    have dist : d a b ≤ t / 5 := by
      have h := hd.tri a z b
      rw [hd.symm z b] at h
      linarith only [h, da, db]
    exact diff ((la c left).trans ((close a ha.1 b (prior_other x y hb) dist).trans
      (lb c right).symm))
  rcases le_total (mass d t (prior x y) x) (mass d t (prior y x) y) with le | le
  · exact Or.inl (paid_of_le hd ht hxy he sep le)
  · exact Or.inr (paid_of_le hd ht hxy.symm ((hd.symm y x).le.trans he) sep.symm le)

end IntervalLink.Mass
