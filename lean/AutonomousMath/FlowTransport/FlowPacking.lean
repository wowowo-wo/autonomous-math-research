import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Real

/-!
# Greedy tests and the cardinality of a cone

The index type of demands is arbitrary and finite. The variables 'x' and 'q'
are normalized demands and tests, respectively. The full packing result
derives the exponent by comparing disjoint balls with a spherical shell.
-/
namespace FlowPacking

open Finset Metric MeasureTheory Module
open scoped RealInnerProductSpace

variable {D : Type*} [Fintype D]

def pair (x q : D → ℝ) : ℝ := ∑ d, x d * q d

theorem pair_scale (x q : D → ℝ) (r : ℝ) :
    pair (fun d => x d / r) q = pair x q / r := by
  unfold pair
  rw [Finset.sum_div]
  exact sum_congr rfl (fun d _ => div_mul_eq_mul_div _ _ _)

def Passes (x : D → ℝ) (Q : Set (D → ℝ)) : Prop :=
  ∀ q ∈ Q, pair x q ≤ 1

/-- A maximizer violating the enlarged demand body normalizes to a point
in the full intersection, with a strict margin against every earlier test. -/
theorem greedy_step {η : ℝ} (hη : 0 < η) {Q T : Set (D → ℝ)}
    {y q : D → ℝ} (hy : ∀ d, 0 ≤ y d)
    (ht : Passes y T) (hmax : ∀ p ∈ Q, pair y p ≤ pair y q)
    (hgap : 1 + η < pair y q) :
    let x := fun d => y d / pair y q
    (∀ d, 0 ≤ x d) ∧ Passes x Q ∧ pair x q = 1 ∧
      ∀ p ∈ T, pair x p < 1 / (1 + η) := by
  have hp : 0 < pair y q := by linarith
  refine ⟨fun d => div_nonneg (hy d) hp.le, ?_, ?_, ?_⟩
  · intro p h
    rw [pair_scale, div_le_iff₀ hp, one_mul]
    exact hmax p h
  · rw [pair_scale, div_self hp.ne']
  · intro p h
    rw [pair_scale]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (ht p h) hp.le)
      (one_div_lt_one_div_of_lt (by linarith) hgap)

/-- The two off-diagonal inequalities are asymmetric. The reverse one
uses feasibility of the previous demand for the full family. -/
theorem greedy_pairs {η : ℝ} (hη : 0 < η) {Q T : Set (D → ℝ)}
    {y q oldX oldQ : D → ℝ} (hy : ∀ d, 0 ≤ y d)
    (ht : Passes y T) (hq : q ∈ Q) (ho : oldQ ∈ T)
    (hold : Passes oldX Q) (hmax : ∀ p ∈ Q, pair y p ≤ pair y q)
    (hgap : 1 + η < pair y q) :
    let x := fun d => y d / pair y q
    pair x q = 1 ∧ pair x oldQ < 1 / (1 + η) ∧ pair oldX q ≤ 1 := by
  obtain ⟨_, _, he, hlt⟩ := greedy_step hη hy ht hmax hgap
  exact ⟨he, hlt oldQ ho, hold q hq⟩

variable {s : ℕ}

def combination (r : Fin s → D → ℝ) (a : Fin s → ℝ) (d : D) : ℝ :=
  ∑ i, a i * r i d

theorem pair_combination (r : Fin s → D → ℝ) (x : D → ℝ) (a : Fin s → ℝ) :
    pair x (combination r a) = ∑ i, a i * pair x (r i) := by
  simp only [combination, pair, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun d _ => mul_left_comm _ _ _))

theorem pair_nonneg {x y : D → ℝ} (hx : ∀ d, 0 ≤ x d) (hy : ∀ d, 0 ≤ y d) :
    0 ≤ pair x y :=
  sum_nonneg (fun d _ => mul_nonneg (hx d) (hy d))

noncomputable def code (r : Fin s → D → ℝ) (x : D → ℝ) (a : Fin s → ℝ) :
    EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 (fun i => Real.sqrt (a i * pair x (r i)))

theorem code_sq {r : Fin s → D → ℝ} {x : D → ℝ} {a : Fin s → ℝ}
    (hr : ∀ i d, 0 ≤ r i d) (hx : ∀ d, 0 ≤ x d) (ha : ∀ i, 0 ≤ a i) (i : Fin s) :
    (code r x a i)^2 = a i * pair x (r i) :=
  Real.sq_sqrt (mul_nonneg (ha i) (pair_nonneg hx (hr i)))

theorem code_mass {r : Fin s → D → ℝ} {x : D → ℝ} {a : Fin s → ℝ}
    (hr : ∀ i d, 0 ≤ r i d) (hx : ∀ d, 0 ≤ x d) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, (code r x a i)^2 = pair x (combination r a) := by
  rw [pair_combination]
  exact sum_congr rfl (fun i _ => code_sq hr hx ha i)

theorem code_norm {r : Fin s → D → ℝ} {x : D → ℝ} {a : Fin s → ℝ}
    (hr : ∀ i d, 0 ≤ r i d) (hx : ∀ d, 0 ≤ x d) (ha : ∀ i, 0 ≤ a i)
    (he : pair x (combination r a) = 1) : ‖code r x a‖ = 1 := by
  have hn := EuclideanSpace.real_norm_sq_eq (code r x a)
  rw [code_mass hr hx ha, he] at hn
  nlinarith [norm_nonneg (code r x a)]

theorem code_cauchy {r : Fin s → D → ℝ} {x y : D → ℝ} {a b : Fin s → ℝ}
    (hr : ∀ i d, 0 ≤ r i d) (hx : ∀ d, 0 ≤ x d) (hy : ∀ d, 0 ≤ y d)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, code r x a i * code r y b i ≤
      Real.sqrt (pair x (combination r b)) * Real.sqrt (pair y (combination r a)) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (code r x b) (code r y a)
  rw [code_mass hr hx hb, code_mass hr hy ha] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro i _
  change Real.sqrt (a i * pair x (r i)) * Real.sqrt (b i * pair y (r i)) =
    Real.sqrt (b i * pair x (r i)) * Real.sqrt (a i * pair y (r i))
  rw [← Real.sqrt_mul (mul_nonneg (ha i) (pair_nonneg hx (hr i))),
      ← Real.sqrt_mul (mul_nonneg (hb i) (pair_nonneg hx (hr i)))]
  congr 1
  ring

private theorem margin {η a b : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (ha : a ≤ 1) (hb : b < 1 / (1 + η)) :
    Real.sqrt a * Real.sqrt b < 1 - η / 4 := by
  have h1 : Real.sqrt a ≤ 1 := by
    simpa using Real.sqrt_le_sqrt ha
  have h2 := Real.sqrt_le_sqrt hb.le
  have hp : 0 < 1 + η := by linarith
  have h3 : 1 / (1 + η) < (1 - η / 4)^2 := by
    rw [div_lt_iff₀ hp]
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hu), mul_nonneg hη.le (sq_nonneg η)]
  have h4 : Real.sqrt (1 / (1 + η)) < 1 - η / 4 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 / (1 + η) by positivity),
      Real.sqrt_nonneg (1 / (1 + η))]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (Real.sqrt_nonneg b) h1) (h2.trans_lt h4)

theorem code_distance {r : Fin s → D → ℝ} {x y : D → ℝ} {a b : Fin s → ℝ} {η : ℝ}
    (hη : 0 < η) (hu : η ≤ 1)
    (hr : ∀ i d, 0 ≤ r i d) (hx : ∀ d, 0 ≤ x d) (hy : ∀ d, 0 ≤ y d)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hxx : pair x (combination r a) = 1) (hyy : pair y (combination r b) = 1)
    (hxy : pair x (combination r b) ≤ 1)
    (hyx : pair y (combination r a) < 1 / (1 + η)) :
    η / 2 < dist (code r x a) (code r y b) ^ 2 := by
  have hdot := lt_of_le_of_lt (code_cauchy hr hx hy ha hb) (margin hη hu hxy hyx)
  have eq (u v : EuclideanSpace ℝ (Fin s)) :
      dist u v ^ 2 = ∑ i, (u i)^2 + ∑ i, (v i)^2 - 2 * ∑ i, u i * v i := by
    rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Real.dist_eq, sq_abs]
    ring
  rw [eq, code_mass hr hx ha, code_mass hr hy hb, hxx, hyy]
  linarith

variable {I : Type*} [Fintype I]

/-- The disjoint open balls and the open central ball all fit inside
the enlarged unit ball. Haar scaling cancels the unit ball volume. -/
theorem shell_volume {s : ℕ} (u : I → EuclideanSpace ℝ (Fin s)) {r : ℝ}
    (hr : 0 < r) (hu : r < 1) (hn : ∀ i, ‖u i‖ = 1)
    (hsep : ∀ i j, i ≠ j → 2*r ≤ dist (u i) (u j)) :
    (Fintype.card I : ℝ) * r ^ s ≤ (1+r)^s - (1-r)^s := by
  let E := EuclideanSpace ℝ (Fin s)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let U : Set E := ⋃ i, ball (u i) r
  have hb (x : E) {t : ℝ} (ht : 0 < t) :
      μ.real (ball x t) = t ^ s * μ.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ x ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _), measureReal_def]
    change t ^ finrank ℝ (EuclideanSpace ℝ (Fin s)) * _ = _
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hp : 0 < μ.real (ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_ne_top
  have hd : Pairwise (fun i j => Disjoint (ball (u i) r) (ball (u j) r)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    have ht := dist_triangle (u i) x (u j)
    rw [dist_comm (u i) x] at ht
    linarith [hsep i j hij, mem_ball.mp hi, mem_ball.mp hj]
  have hi : Disjoint U (ball (0 : E) (1-r)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hz
    obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hx
    have ht := dist_triangle (u i) x 0
    rw [dist_comm (u i) x, dist_zero_right (u i), hn i] at ht
    linarith [mem_ball.mp hx, mem_ball.mp hz]
  have hs : U ∪ ball (0 : E) (1-r) ⊆ ball (0 : E) (1+r) := by
    intro x hx
    apply mem_ball.mpr
    rcases hx with hx | hx
    · obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hx
      have ht := dist_triangle x (u i) 0
      rw [dist_zero_right (u i), hn i] at ht
      linarith [mem_ball.mp hx]
    · linarith [mem_ball.mp hx]
  have hf : μ U ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono (Set.Subset.trans Set.subset_union_left hs))
  have hsum : μ.real U = (Fintype.card I : ℝ) * (r ^ s * μ.real (ball (0 : E) 1)) := by
    unfold U
    rw [measureReal_iUnion_fintype (μ := μ) (f := fun i => ball (u i) r) hd
      (fun _ => measurableSet_ball) (fun _ => measure_ball_ne_top)]
    simp only [fun i => hb (u i) hr, sum_const, card_univ, nsmul_eq_mul]
  have h := measureReal_mono (μ := μ) hs measure_ball_ne_top
  rw [measureReal_union hi measurableSet_ball hf measure_ball_ne_top, hsum,
      hb _ (sub_pos.mpr hu), hb _ (by linarith : (0 : ℝ) < 1+r)] at h
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul, mul_assoc]
  exact le_sub_iff_add_le.mpr h

private theorem shell_width {r : ℝ} (hr : 0 < r) (hu : r < 1) (n : ℕ) :
    (1+r)^(n+1) - (1-r)^(n+1) ≤ (↑(n+1 : ℕ) : ℝ) * (1+r)^n * (2*r) := by
  rw [← geom_sum₂_mul, show (1+r) - (1-r) = 2*r by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), (1+r)^n := by
      refine sum_le_sum ?_
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      calc
        _ ≤ (1+r)^i * (1+r)^(n+1-1-i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 1-r)
            (by linarith : 1-r ≤ 1+r) _) (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le hi']
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem count_factor (n : ℕ) (hn : 1 ≤ n) :
    (↑(n+1 : ℕ) : ℝ) * 2 ≤ (4 : ℝ)^n := by
  induction n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      have h := ih (Nat.succ_pos n)
      rw [pow_succ]
      push_cast at h ⊢
      linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Sphere packing with a dimension-independent base and the surface
dimension in the exponent. The ambient dimension here is at least two. -/
theorem sphere_packing {s : ℕ} (hs : 2 ≤ s) {η : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (u : I → EuclideanSpace ℝ (Fin s)) (hn : ∀ i, ‖u i‖ = 1)
    (hsep : ∀ i j, i ≠ j → η / 2 < dist (u i) (u j) ^ 2) :
    (Fintype.card I : ℝ) ≤ (20 / Real.sqrt η) ^ (s-1) := by
  let r := Real.sqrt η / 4
  have hq : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hr : 0 < r := by unfold r; positivity
  have hsmall : r ≤ 1/4 := by
    have h := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_one] at h
    unfold r
    linarith
  have hr1 : r < 1 := by linarith
  have hd : ∀ i j, i ≠ j → 2*r ≤ dist (u i) (u j) := by
    intro i j hij
    unfold r
    apply le_of_sq_le_sq _ dist_nonneg
    nlinarith [Real.sq_sqrt hη.le, hsep i j hij]
  have hv := shell_volume u hr hr1 hn hd
  cases s with
  | zero => exact (Nat.not_succ_le_zero 1 hs).elim
  | succ n =>
    have hfac := count_factor n (Nat.le_of_succ_le_succ hs)
    have hbase : 4 * (1+r) ≤ (20 / Real.sqrt η) * r := by
      have h : (20 / Real.sqrt η) * r = 5 := by
        unfold r
        field_simp
        ring
      linarith
    rw [Nat.succ_sub_one]
    apply le_of_mul_le_mul_right _ (pow_pos hr (n+1))
    calc
      _ ≤ (↑(n+1 : ℕ) : ℝ) * (1+r)^n * (2*r) :=
        hv.trans (shell_width hr hr1 n)
      _ = (↑(n+1 : ℕ) : ℝ) * 2 * (1+r)^n * r := by ring
      _ ≤ (4 : ℝ)^n * (1+r)^n * r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfac (by positivity)) hr.le
      _ = (4 * (1+r))^n * r := by rw [mul_pow]
      _ ≤ ((20 / Real.sqrt η) * r)^n * r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase n) hr.le
      _ = _ := by rw [mul_pow, pow_succ r, mul_assoc]

omit [Fintype I] in
/-- The nonnegative part of a one-dimensional unit sphere is a singleton. -/
private theorem single_code (u : I → EuclideanSpace ℝ (Fin 1))
    (hn : ∀ i, ‖u i‖ = 1) (hp : ∀ i j, 0 ≤ u i j) :
    ∀ i j, u i = u j := by
  have h (i : I) (a : Fin 1) : u i a = 1 := by
    have hu := EuclideanSpace.real_norm_sq_eq (u i)
    rw [hn i, Fintype.sum_subsingleton _ a] at hu
    nlinarith [hp i a]
  intro i j
  ext a
  exact (h i a).trans (h j a).symm

/-- The cone packing lemma. There may be zero or repeated generators.
The coefficients are chosen independently for each test. -/
theorem cone_packing [LinearOrder I] {η : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    {x q : I → D → ℝ} (hx : ∀ i d, 0 ≤ x i d)
    (he : ∀ i, pair (x i) (q i) = 1)
    (hc : ∀ i j, i < j → pair (x i) (q j) ≤ 1 ∧ pair (x j) (q i) < 1 / (1 + η))
    (r : Fin s → D → ℝ) (hr : ∀ k d, 0 ≤ r k d)
    (hcone : ∀ i, ∃ a : Fin s → ℝ, (∀ k, 0 ≤ a k) ∧ q i = combination r a) :
    (Fintype.card I : ℝ) ≤ (20 / Real.sqrt η) ^ (s-1) := by
  choose a ha hqa using hcone
  let u := fun i => code r (x i) (a i)
  have hn (i : I) : ‖u i‖ = 1 :=
    code_norm hr (hx i) (ha i) ((hqa i) ▸ he i : pair (x i) (combination r (a i)) = 1)
  have hd (i j : I) (h : i < j) : η / 2 < dist (u i) (u j) ^ 2 := by
    obtain ⟨hij,hji⟩ := hc i j h
    apply code_distance hη hu hr (hx i) (hx j) (ha i) (ha j)
    · rw [← hqa, he]
    · rw [← hqa, he]
    · rw [← hqa]
      exact hij
    · rw [← hqa]
      exact hji
  have hdist (i j : I) (h : i ≠ j) : η / 2 < dist (u i) (u j) ^ 2 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact hd i j h
    · rw [dist_comm]
      exact hd j i h
  cases s with
  | zero =>
    have hempty : IsEmpty I := ⟨fun i => by
      have hi := EuclideanSpace.real_norm_sq_eq (u i)
      rw [hn i] at hi
      simp at hi⟩
    simp
  | succ s =>
    cases s with
    | zero =>
      have hu' : ∀ i j, u i = u j := single_code u hn
        (fun _ _ => Real.sqrt_nonneg _)
      have hh : Fintype.card I ≤ 1 := by
        apply Fintype.card_le_one_iff.mpr
        intro i j
        by_contra h
        have hh := hdist i j h
        rw [hu' i j, dist_self] at hh
        linarith
      simpa using (show (Fintype.card I : ℝ) ≤ 1 by exact_mod_cast hh)
    | succ k =>
      exact sphere_packing (Nat.succ_le_succ (Nat.succ_pos k)) hη hu u hn hdist

/-- Greedy data before normalization. Only maximality, violation and
passing each earlier test are needed, so every subsequence qualifies. -/
structure Greedy [LinearOrder I] (η : ℝ) (Q : Set (D → ℝ)) (y q : I → D → ℝ) : Prop where
  nonneg : ∀ i d, 0 ≤ y i d
  mem : ∀ i, q i ∈ Q
  maximizes : ∀ i p, p ∈ Q → pair (y i) p ≤ pair (y i) (q i)
  violates : ∀ i, 1 + η < pair (y i) (q i)
  earlier : ∀ i j, i < j → pair (y j) (q i) ≤ 1

omit [Fintype I] in
theorem Greedy.normalize [LinearOrder I] {η : ℝ} {Q : Set (D → ℝ)} {y q : I → D → ℝ}
    (g : Greedy η Q y q) (hη : 0 < η) :
    ∃ x : I → D → ℝ, (∀ i d, 0 ≤ x i d) ∧ (∀ i, Passes (x i) Q) ∧
      (∀ i, pair (x i) (q i) = 1) ∧
      (∀ i j, i < j → pair (x i) (q j) ≤ 1 ∧ pair (x j) (q i) < 1 / (1+η)) := by
  let T (i : I) := {p | ∃ j, j < i ∧ p = q j}
  have ht (i : I) : Passes (y i) (T i) := by
    rintro p ⟨j,hji,rfl⟩
    exact g.earlier j i hji
  have h (i : I) := greedy_step hη (g.nonneg i) (ht i) (g.maximizes i) (g.violates i)
  exact ⟨fun i d => y i d / pair (y i) (q i), fun i => (h i).1,
    fun i => (h i).2.1, fun i => (h i).2.2.1,
    fun i j hij => ⟨(h i).2.1 _ (g.mem j), (h j).2.2.2 _ ⟨i,hij,rfl⟩⟩⟩

/-- The standard coordinate rays show that the number of additions is
finite even without trimming or using the lower-dimensional cover. -/
theorem Greedy.coordinate_bound [LinearOrder I] {η : ℝ} {Q : Set (D → ℝ)} {y q : I → D → ℝ}
    (g : Greedy η Q y q) (hη : 0 < η) (hu : η ≤ 1)
    (hp : ∀ i d, 0 ≤ q i d) :
    (Fintype.card I : ℝ) ≤ (20 / Real.sqrt η) ^ (Fintype.card D - 1) := by
  classical
  obtain ⟨x, hx, _, he, hc⟩ := g.normalize hη
  let e := (Fintype.equivFin D).symm
  let r := fun (k : Fin (Fintype.card D)) (d : D) => if e k = d then (1 : ℝ) else 0
  apply cone_packing hη hu hx he hc r
  · intro k d
    unfold r
    split <;> simp
  · intro i
    refine ⟨fun k => q i (e k), fun k => hp i _, ?_⟩
    funext d
    unfold combination r
    rw [Equiv.sum_comp e (fun t => q i t * (if t = d then (1 : ℝ) else 0))]
    simp

/-- Sum the packing estimates over an arbitrary finite cone cover. Short
lists may be padded by zero vectors. Multiple memberships are harmless. -/
theorem Greedy.cover_bound [LinearOrder I] {η : ℝ} {Q : Set (D → ℝ)} {y q : I → D → ℝ}
    (g : Greedy η Q y q) (hη : 0 < η) (hu : η ≤ 1)
    {J : Type*} [Fintype J] (r : J → Fin s → D → ℝ) (hr : ∀ j k d, 0 ≤ r j k d)
    (hcover : ∀ i, ∃ j : J, ∃ a : Fin s → ℝ, (∀ k, 0 ≤ a k) ∧ q i = combination (r j) a) :
    (Fintype.card I : ℝ) ≤ (Fintype.card J : ℝ) * (20 / Real.sqrt η) ^ (s-1) := by
  classical
  obtain ⟨x, hx, _, he, hc⟩ := g.normalize hη
  choose f hf using hcover
  have h (j : J) : (Fintype.card {i // f i = j} : ℝ) ≤ (20 / Real.sqrt η) ^ (s-1) := by
    apply cone_packing (x := fun i : {i // f i = j} => x i.val)
      (q := fun i => q i.val) hη hu (fun i => hx i.val) (fun i => he i.val)
      (fun i i' hii => hc i.val i'.val hii) (r j) (hr j)
    intro i
    have hi := hf i.val
    rw [i.property] at hi
    exact hi
  have hsum := sum_le_sum (s := univ) (fun j _ => h j)
  have hcard := Fintype.sum_fiberwise f (fun _ => (1 : ℝ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hcard hsum
  exact hcard ▸ hsum

/-- Any attempted infinite run would have a finite prefix longer than
the coordinate packing bound. -/
theorem no_infinite_greedy {η : ℝ} {Q : Set (D → ℝ)} {y q : ℕ → D → ℝ}
    (hη : 0 < η) (hu : η ≤ 1) (hp : ∀ i d, 0 ≤ q i d) :
    ¬ Greedy η Q y q := by
  intro g
  obtain ⟨n, hn⟩ := exists_nat_gt ((20 / Real.sqrt η) ^ (Fintype.card D - 1))
  have gf : Greedy η Q (fun i : Fin n => y i.val) (fun i => q i.val) :=
    ⟨fun i => g.nonneg _, fun i => g.mem _, fun i => g.maximizes _,
      fun i => g.violates _, fun i j hij => g.earlier i.val j.val hij⟩
  have h := gf.coordinate_bound hη hu (fun i => hp i.val)
  rw [Fintype.card_fin] at h
  exact (not_lt_of_ge h) hn

/-- Remove the largest nonnegative multiple of a ray. At least one
positive coordinate of the ray vanishes in the remainder. -/
theorem drop_ray {v x : D → ℝ} (hv : ∀ d, 0 ≤ v d) (hx : ∀ d, 0 ≤ x d)
    (hpos : ∃ d, 0 < v d) :
    ∃ (d : D) (t : ℝ), 0 < v d ∧ 0 ≤ t ∧
      (x - t • v) d = 0 ∧ ∀ z, 0 ≤ (x - t • v) z := by
  classical
  let S := univ.filter fun d => 0 < v d
  have hS : S.Nonempty := by
    obtain ⟨d,hd⟩ := hpos
    exact ⟨d, mem_filter.mpr ⟨mem_univ d,hd⟩⟩
  obtain ⟨d, hd, hmin⟩ := exists_min_image S (fun i => x i / v i) hS
  have hd' := (mem_filter.mp hd).2
  refine ⟨d, x d / v d, hd', div_nonneg (hx _) hd'.le, ?_, ?_⟩
  · change x d - x d / v d * v d = 0
    rw [div_mul_cancel₀ _ hd'.ne', sub_self]
  · intro z
    change 0 ≤ x z - x d / v d * v z
    by_cases hz : 0 < v z
    · exact sub_nonneg.mpr ((le_div_iff₀ hz).mp
        (hmin z (mem_filter.mpr ⟨mem_univ z,hz⟩)))
    · rw [le_antisymm (not_lt.mp hz) (hv z), mul_zero, sub_zero]
      exact hx z

/-- On 'D' active coordinates, a subspace of dimension at most 's'
has its nonnegative orthant covered by at most |D|^s cones of at most
's' nonnegative generators each. Zero rays pad shorter branches. -/
theorem orthant_cover [Nonempty D] (W : Submodule ℝ (D → ℝ))
    (hdim : finrank ℝ W ≤ s) :
    ∃ r : (Fin s → D) → Fin s → D → ℝ, (∀ j k d, 0 ≤ r j k d) ∧
      ∀ x ∈ W, (∀ d, 0 ≤ x d) →
        ∃ (j : Fin s → D) (a : Fin s → ℝ), (∀ k, 0 ≤ a k) ∧ x = combination (r j) a := by
  classical
  induction s generalizing W with
  | zero =>
    have hw : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    refine ⟨fun _ _ _ => 0, fun _ _ _ => le_rfl, ?_⟩
    intro x hx _
    rw [hw, Submodule.mem_bot] at hx
    refine ⟨Fin.elim0, fun _ => 0, fun _ => le_rfl, ?_⟩
    ext d
    simp [combination, hx]
  | succ n ih =>
    by_cases hv : ∃ v ∈ W, (∀ d, 0 ≤ v d) ∧ ∃ d, 0 < v d
    · obtain ⟨v, hvW, hv, hp⟩ := hv
      let V (d : D) : Submodule ℝ (D → ℝ) :=
        if 0 < v d then W ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : D => ℝ) d)
        else ⊥
      have hV (d : D) : finrank ℝ (V d) ≤ n := by
        by_cases h : 0 < v d
        · have hlt : V d < W := by
            unfold V
            rw [ite_eq_left h]
            refine lt_of_le_of_ne inf_le_left ?_
            intro he
            have hv' : v ∈ W ⊓ LinearMap.ker
                (LinearMap.proj (R := ℝ) (φ := fun _ : D => ℝ) d) := by rw [he]; exact hvW
            exact h.ne' (LinearMap.mem_ker.mp hv'.2)
          exact Nat.le_of_lt_succ
            ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hdim)
        · unfold V
          rw [ite_eq_right h, Submodule.finrank_eq_zero.mpr (rfl : (⊥ : Submodule ℝ (D → ℝ)) = ⊥)]
          exact Nat.zero_le _
      choose R hR hrep using fun d => ih (V d) (hV d)
      let r (j : Fin (n+1) → D) : Fin (n+1) → D → ℝ :=
        Fin.cons v (R (j 0) (fun k => j k.succ))
      refine ⟨r, ?_, ?_⟩
      · intro j k d
        refine Fin.cases ?_ (fun i => ?_) k
        · simpa [r] using hv d
        · simpa [r] using hR (j 0) (fun k => j k.succ) i d
      intro x hx hxp
      obtain ⟨d,t,hd,ht,hz,hw⟩ := drop_ray hv hxp hp
      have hmem : x - t • v ∈ V d := by
        unfold V
        rw [ite_eq_left hd]
        exact ⟨W.sub_mem hx (W.smul_mem t hvW), LinearMap.mem_ker.mpr hz⟩
      obtain ⟨j,a,ha,he⟩ := hrep d _ hmem hw
      refine ⟨Fin.cons d j, Fin.cons t a, ?_, ?_⟩
      · intro k
        refine Fin.cases ?_ (fun i => ?_) k
        · simpa using ht
        · simpa using ha i
      · funext z
        have hh := congrFun he z
        change x z - t * v z = ∑ i, a i * R d j i z at hh
        simp only [combination, Fin.sum_univ_succ, r, Fin.cons_zero, Fin.cons_succ]
        linarith
    · refine ⟨fun _ _ _ => 0, fun _ _ _ => le_rfl, ?_⟩
      intro x hx hp
      refine ⟨fun _ => Classical.arbitrary D, fun _ => 0, fun _ => le_rfl, ?_⟩
      funext z
      have hz : ¬0 < x z := fun h => hv ⟨x,hx,hp,z,h⟩
      simp [combination, le_antisymm (not_lt.mp hz) (hp z)]

/-- Add standard basis rays on unused coordinates without increasing the
number of branches. The index type is split into active D and unused U. -/
theorem extended_cover [Nonempty D] {U : Type*} [Fintype U]
    (W : Submodule ℝ (D → ℝ)) (hdim : finrank ℝ W ≤ s) :
    ∃ r : (Fin s → D) → Fin (s + Fintype.card U) → (D ⊕ U) → ℝ,
      (∀ j k d, 0 ≤ r j k d) ∧
      ∀ x : (D ⊕ U) → ℝ, (fun d => x (.inl d)) ∈ W → (∀ d, 0 ≤ x d) →
        ∃ (j : Fin s → D) (a : Fin (s + Fintype.card U) → ℝ),
          (∀ k, 0 ≤ a k) ∧ x = combination (r j) a := by
  classical
  obtain ⟨R,hR,hrep⟩ := orthant_cover W hdim
  let e := (Fintype.equivFin U).symm
  let E : Fin s ⊕ Fin (Fintype.card U) ≃ Fin (s + Fintype.card U) := finSumFinEquiv
  let basis (i : Fin (Fintype.card U)) (d : U) : ℝ := if e i = d then 1 else 0
  let S (j : Fin s → D) : Fin s ⊕ Fin (Fintype.card U) → (D ⊕ U) → ℝ :=
    Sum.elim (fun i => Sum.elim (R j i) (fun _ => 0))
      (fun i => Sum.elim (fun _ => 0) (basis i))
  refine ⟨fun j i => S j (E.symm i), ?_, ?_⟩
  · intro j i d
    change 0 ≤ S j (E.symm i) d
    cases E.symm i with
    | inl k =>
      cases d with
      | inl t => exact hR j k t
      | inr t => exact le_rfl
    | inr k =>
      cases d with
      | inl t => exact le_rfl
      | inr t =>
        change 0 ≤ basis k t
        unfold basis
        split <;> simp
  intro x hx hp
  obtain ⟨j,a,ha,he⟩ := hrep _ hx (fun d => hp (.inl d))
  let coeff : Fin s ⊕ Fin (Fintype.card U) → ℝ :=
    Sum.elim a (fun k => x (.inr (e k)))
  refine ⟨j, fun i => coeff (E.symm i), ?_, ?_⟩
  · intro i
    change 0 ≤ coeff (E.symm i)
    cases E.symm i with
    | inl k => exact ha k
    | inr k => exact hp _
  · funext d
    unfold combination
    rw [← E.sum_comp, Fintype.sum_sum_type]
    cases d with
    | inl z =>
      simpa [S, coeff, combination] using congrFun he z
    | inr z =>
      simp only [Equiv.symm_apply_apply, S, coeff, Sum.elim_inl, Sum.elim_inr,
        mul_zero, sum_const_zero, zero_add, basis]
      rw [Equiv.sum_comp e (fun t => x (.inr t) * (if t = z then (1 : ℝ) else 0))]
      simp

/-- A single fixed system on the active coordinates costs at most |D|^s
cones. Each unused coordinate increases only the dimension of a cone. -/
theorem Greedy.subspace_bound [LinearOrder I] [Nonempty D] {U : Type*} [Fintype U]
    {η : ℝ} {Q : Set ((D ⊕ U) → ℝ)} {y q : I → (D ⊕ U) → ℝ}
    (g : Greedy η Q y q) (hη : 0 < η) (hu : η ≤ 1)
    (hp : ∀ i d, 0 ≤ q i d)
    (W : Submodule ℝ (D → ℝ)) (hdim : finrank ℝ W ≤ s)
    (hw : ∀ i, (fun d => q i (.inl d)) ∈ W) :
    (Fintype.card I : ℝ) ≤ (Fintype.card D : ℝ)^s *
      (20 / Real.sqrt η) ^ (s + Fintype.card U - 1) := by
  obtain ⟨r,hr,hrep⟩ := extended_cover (U := U) W hdim
  have h := g.cover_bound hη hu r hr (fun i => hrep (q i) (hw i) (hp i))
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

#print axioms greedy_pairs
#print axioms code_distance
#print axioms shell_volume
#print axioms sphere_packing
#print axioms cone_packing
#print axioms Greedy.cover_bound
#print axioms no_infinite_greedy
#print axioms orthant_cover
#print axioms extended_cover
#print axioms Greedy.subspace_bound

end FlowPacking
