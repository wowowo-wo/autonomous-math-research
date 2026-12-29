import IntervalLink.Basic

/-!
# Exponential mass in an interval

The mass at a vertex sums weights over the whole ambient space. A point
contributes when it lies within distance `t/10` of the component in the
current interval. We bound the logarithm by two log ball sizes.
-/

open Finset Real
namespace IntervalLink.Mass

variable {V : Type*} {d : V → V → ℝ} {t R : ℝ} {x y : V} {I J : Set V}

/-- Binary colorings constant along edges of length at most `t` in `I`. -/
def Stable (d : V → V → ℝ) (t : ℝ) (I : Set V) (c : V → Prop) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, d a b ≤ t → (c a ↔ c b)

/-- Only the component of the chosen endpoint contributes to the neighborhood. -/
def Linked (d : V → V → ℝ) (t : ℝ) (I : Set V) (x y : V) : Prop :=
  y ∈ I ∧ ∀ c : V → Prop, Stable d t I c → (c x ↔ c y)

theorem Stable.restrict {c : V → Prop} (h : Stable d t J c) (inc : I ⊆ J) :
    Stable d t I c :=
  fun a ha b hb => h a (inc ha) b (inc hb)

variable [Fintype V]

noncomputable def near (d : V → V → ℝ) (t : ℝ) (I : Set V) (x : V) : Finset V := by
  classical
  exact univ.filter fun z => ∃ a, Linked d t I x a ∧ d a z ≤ t / 10

theorem mem_near {z : V} :
    z ∈ near d t I x ↔ ∃ a, Linked d t I x a ∧ d a z ≤ t / 10 := by
  classical
  simp only [near, mem_filter, mem_univ, true_and]

theorem near_mono (inc : I ⊆ J) : near d t I x ⊆ near d t J x := by
  intro z hz
  obtain ⟨a, ⟨ha, h⟩, da⟩ := mem_near.mp hz
  exact mem_near.mpr ⟨a, ⟨inc ha, fun c hc => h c (hc.restrict inc)⟩, da⟩

noncomputable def weight (d : V → V → ℝ) (t : ℝ) (x z : V) : ℝ :=
  exp (-(d x z / t))

noncomputable def mass (d : V → V → ℝ) (t : ℝ) (I : Set V) (x : V) : ℝ :=
  ∑ z ∈ near d t I x, weight d t x z

noncomputable def ball (d : V → V → ℝ) (x : V) (r : ℝ) : Finset V :=
  univ.filter fun z => d x z ≤ r

noncomputable def size (d : V → V → ℝ) (x : V) (r : ℝ) : ℝ :=
  (ball d x r).card

noncomputable def score (d : V → V → ℝ) (t : ℝ) (I : Set V) (x : V) : ℝ :=
  log (mass d t I x)

theorem size_one (hd : Metric d) (hr : 0 ≤ R) (x : V) : 1 ≤ size d x R := by
  have h : 0 < (ball d x R).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, (hd.refl x).le.trans hr⟩⟩
  unfold size
  exact_mod_cast h

theorem size_top (d : V → V → ℝ) (x : V) (R : ℝ) :
    size d x R ≤ Fintype.card V := by
  unfold size
  exact_mod_cast card_le_univ (ball d x R)

theorem log_size_mono (hd : Metric d) {r : ℝ} (hr : 0 ≤ r) (le : r ≤ R) (x : V) :
    log (size d x r) ≤ log (size d x R) := by
  apply Real.log_le_log (zero_lt_one.trans_le (size_one hd hr x))
  have inc : ball d x r ⊆ ball d x R :=
    fun z hz => mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.trans le⟩
  unfold size
  exact_mod_cast card_le_card inc

private theorem mass_lower (d : V → V → ℝ) (ht : 0 < t) (hx : x ∈ I) :
    size d x (t / 10) * exp (-(1 / 10)) ≤ mass d t I x := by
  have sub : ball d x (t / 10) ⊆ near d t I x :=
    fun _ hz => mem_near.mpr ⟨x, ⟨hx, fun _ _ => Iff.rfl⟩, (mem_filter.mp hz).2⟩
  calc
    _ = ∑ _z ∈ ball d x (t / 10), exp (-(1 / 10)) := by
      rw [sum_const, nsmul_eq_mul, size]
    _ ≤ ∑ z ∈ ball d x (t / 10), weight d t x z := by
      refine sum_le_sum fun z hz => exp_le_exp.mpr (neg_le_neg ?_)
      apply (div_le_iff₀ ht).mpr
      linarith only [(mem_filter.mp hz).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (exp_pos _).le)

theorem mass_pos (hd : Metric d) (ht : 0 < t) (hx : x ∈ I) : 0 < mass d t I x :=
  (mul_pos (zero_lt_one.trans_le (size_one hd (by positivity : 0 ≤ t / 10) x))
    (exp_pos _)).trans_le (mass_lower d ht hx)

theorem score_mono (hd : Metric d) (ht : 0 < t) (hx : x ∈ I) (inc : I ⊆ J) :
    score d t I x ≤ score d t J x :=
  Real.log_le_log (mass_pos hd ht hx) (sum_le_sum_of_subset_of_nonneg
    (near_mono inc) (fun _ _ _ => (exp_pos _).le))

theorem score_lower (hd : Metric d) (ht : 0 < t) (hx : x ∈ I) :
    log (size d x (t / 10)) - 1 / 10 ≤ score d t I x := by
  have pos := zero_lt_one.trans_le (size_one hd (by positivity : 0 ≤ t / 10) x)
  have h := Real.log_le_log (mul_pos pos (exp_pos _)) (mass_lower d ht hx)
  rw [Real.log_mul pos.ne' (exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at h
  exact h

private theorem mass_upper (hd : Metric d) (ht : 0 < t)
    (hr : log (100 * Fintype.card V) * t ≤ R) (I : Set V) (x : V) :
    mass d t I x ≤ size d x R + 1 / 100 := by
  have hn : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩)
  calc
    _ ≤ ∑ z : V, weight d t x z := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ ∑ z : V, ((if d x z ≤ R then (1 : ℝ) else 0) + (100 * (Fintype.card V : ℝ))⁻¹) := by
      refine sum_le_sum fun z _ => ?_
      unfold weight
      split
      · exact (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (hd.nonneg x z) ht.le))).trans
          (le_add_of_nonneg_right (by positivity))
      · rename_i far
        have h := (le_div_iff₀ ht).mpr (hr.trans (le_of_not_ge far))
        have small := exp_le_exp.mpr (neg_le_neg h)
        rw [exp_neg (log _), exp_log (by positivity)] at small
        rwa [zero_add]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
      unfold size ball
      congr 1
      field_simp

theorem score_upper (hd : Metric d) (ht : 0 < t) (hx : x ∈ I) (hr0 : 0 ≤ R)
    (hr : log (100 * Fintype.card V) * t ≤ R) :
    score d t I x ≤ log (size d x R) + 1 / 100 := by
  have h := size_one hd hr0 x
  have bound : mass d t I x ≤ size d x R * exp (1 / 100) := by
    refine (mass_upper hd ht hr I x).trans ?_
    have mult := mul_le_mul_of_nonneg_left (add_one_le_exp (1 / 100))
      (zero_le_one.trans h)
    linarith only [h, mult]
  have final := Real.log_le_log (mass_pos hd ht hx) bound
  rwa [Real.log_mul (zero_lt_one.trans_le h).ne' (exp_pos _).ne', Real.log_exp] at final

end IntervalLink.Mass
