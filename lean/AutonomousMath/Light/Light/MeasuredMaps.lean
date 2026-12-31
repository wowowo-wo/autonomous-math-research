import Light.ChartPlane
import Light.Density
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

namespace Light.Charts
open Set Metric Filter Topology TopologicalSpace MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- A Borel replacement of a coarse approximation, even when the
coordinates given by the metric argument are not measurable. -/
theorem BallApprox.borel {x : X} {r T e : ℝ} {F : X → Plane}
    (h : BallApprox x r T e F) (hr : 0 < r) (ht : 0 < T) (he : 0 < e) :
    ∃ G : X → Plane, Measurable G ∧ BallApprox x r T (5*e) G := by
  classical
  let S := closedBall x (T*r)
  have hx : x ∈ S := mem_closedBall_self (by positivity)
  have : Nonempty S := ⟨⟨x,hx⟩⟩
  let s (n : ℕ) : X := denseSeq S n
  let p (y : X) (n : ℕ) := dist y (s n) < e*r ∨ y ∉ S
  have exist : ∀ y, ∃ n, p y n := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨n,hn⟩ := denseRange_iff.mp (denseRange_denseSeq S) ⟨y,hy⟩ (e*r) (by positivity)
      exact ⟨n,Or.inl hn⟩
    exact ⟨0,Or.inr hy⟩
  have hm : ∀ n, MeasurableSet {y | p y n} := fun _ =>
    isOpen_ball.measurableSet.union (isClosed_closedBall.measurableSet.compl)
  let g (y : X) := s (Nat.find (exist y))
  let G (y : X) := if y = x then (0 : Plane) else F (g y)
  have mg : Measurable G := Measurable.ite (measurableSet_singleton x) measurable_const
    ((measurable_of_countable (fun k => F (s k))).comp (measurable_find exist hm))
  have near (y : X) (hy : y ∈ S) : dist (G y) (F y) < 2*e := by
    by_cases eq : y = x
    · subst y
      simp only [G,ite_eq_left rfl,h.1,dist_self]
      positivity
    simp only [G,ite_eq_right eq]
    have dy : dist y (g y) < e*r := (Nat.find_spec (exist y)).resolve_right (by simpa)
    have sub := (abs_lt.mp (h.2.1 y hy (g y) (denseSeq S _).property)).2
    rw [dist_comm]
    linarith [(div_lt_iff₀ hr).mpr dy]
  refine ⟨G,mg,by simp [G],?_,?_,?_⟩
  · intro y hy z hz
    have ny := near y hy
    have nz := near z hz
    obtain ⟨l,u⟩ := abs_lt.mp (h.2.1 y hy z hz)
    have a := dist_triangle4 (F y) (G y) (G z) (F z)
    have b := dist_triangle4 (G y) (F y) (F z) (G z)
    rw [dist_comm (F y) (G y)] at a
    rw [dist_comm (F z) (G z)] at b
    apply abs_lt.mpr
    constructor <;> linarith
  · rintro _ ⟨y,hy,rfl⟩
    have d := mem_ball.mp (h.2.2.1 (mem_image_of_mem F hy))
    exact mem_ball.mpr ((dist_triangle _ (F y) _).trans_lt (by linarith [near y hy]))
  · intro v hv
    obtain ⟨y,hy,hd⟩ := h.2.2.2 v hv
    exact ⟨y,hy,(dist_triangle _ (F y) _).trans_lt (by linarith [near y hy])⟩

/-- One sequence of Borel approximations with domains exhausting the rescaled spaces locally. -/
structure Exhaustion (x : ℕ → X) (r : ℕ → ℝ) where
  T : ℕ → ℝ
  e : ℕ → ℝ
  F : ℕ → X → Plane
  large : Tendsto T atTop atTop
  small : Tendsto e atTop (𝓝 0)
  meas : ∀ n, Measurable (F n)
  approx : ∀ᶠ n in atTop, BallApprox (x n) (r n) (T n) (e n) (F n)

theorem measurable_exhaustion {x : ℕ → X} {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (h : PointedLimit Plane x r) : Nonempty (Exhaustion x r) := by
  classical
  let t (k : ℕ) := (k:ℝ) + 1
  let e (k : ℕ) := 1 / t k
  have hex (k : ℕ) : ∃ a : ℕ, ∀ n ≥ a, ∃ G : X → Plane, Measurable G ∧
      BallApprox (x n) (r n) (t k) (5*e k) G := by
    have ht : 0 < t k := by unfold t; positivity
    have he : 0 < e k := by unfold e; positivity
    apply eventually_atTop.mp
    filter_upwards [h _ ht _ he] with n hn
    obtain ⟨F,hF⟩ := hn
    exact hF.borel (hr _) ht he
  choose a ha using hex
  let b (n : ℕ) := Nat.findGreatest (fun k => a k ≤ n) n
  have hb : Tendsto b atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (a i)] with n le hi
    exact Nat.le_findGreatest le hi
  have existsG (n : ℕ) : ∃ G : X → Plane, Measurable G ∧
      (a 0 ≤ n → BallApprox (x n) (r n) (t (b n)) (5*e (b n)) G) := by
    by_cases hn : a 0 ≤ n
    · have bound : a (b n) ≤ n := Nat.findGreatest_spec (P := fun k => a k ≤ n) (Nat.zero_le n) hn
      obtain ⟨G,mg,hg⟩ := ha _ n bound
      exact ⟨G,mg,fun _ => hg⟩
    exact ⟨fun _ => 0,measurable_const,fun h' => (hn h').elim⟩
  choose G mg hg using existsG
  refine ⟨⟨fun n => t (b n),fun n => 5*e (b n),G,?_,?_,mg,?_⟩⟩
  · exact tendsto_atTop_mono (fun n => show (b n:ℝ) ≤ t (b n) by unfold t; linarith)
      (tendsto_natCast_atTop_atTop.comp hb)
  · have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (he.comp hb).const_mul (5:ℝ)
  · filter_upwards [eventually_ge_atTop (a 0)] with n hn
    exact hg _ hn

end Light.Charts
