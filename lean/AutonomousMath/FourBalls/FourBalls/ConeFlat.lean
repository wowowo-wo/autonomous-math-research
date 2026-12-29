import FourBalls.ConeFrame
import FourBalls.ConeSupport
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # The flat obtained from an expanding sequence of frames -/

namespace FourBalls
open Filter Topology
open scoped ENNReal
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

namespace Frame

variable {R : ℕ → ℝ} {ω : Ultrafilter ℕ}

private theorem converges {f : ℕ → ℝ} {a K : ℝ}
    (hr : Tendsto R (ω : Filter ℕ) atTop)
    (est : ∀ᶠ n in (ω : Filter ℕ), |f n - a| ≤ K / R n) :
    Tendsto f (ω : Filter ℕ) (𝓝 a) := by
  have t := (tendsto_const_nhds (x := K)).div_atTop hr
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) est t

/-- The limiting flat works for every free ultrafilter. -/
theorem integrate (g : ∀ n, Frame X (R n))
    (pos : ∀ n, 0 < R n) (grows : Tendsto R atTop atTop)
    (free : (ω : Filter ℕ) ≤ atTop) :
    ∃ D : ConeData X, D.ultra = ω ∧ D.scale = (fun n => (g n).scale) ∧
      D.base = (fun n => (g n).f 0 0 0) ∧ Nonempty (Flat (Cone D)) := by
  let D : ConeData X := {
    base := fun n => (g n).f 0 0 0
    scale := fun n => (g n).scale
    pos := fun n => (pos n).trans_le (g n).large
    grows := tendsto_atTop_mono (fun n => (g n).large) grows
    ultra := ω
    free := free }
  have hr := grows.mono_left free
  have large (x : ℝ) : ∀ᶠ n in (ω : Filter ℕ), |x| ≤ R n :=
    hr.eventually (eventually_ge_atTop |x|)
  have metricLimit (x y z u v w : ℝ) :
      Tendsto (fun n => dist ((g n).f x y z) ((g n).f u v w) / (g n).scale)
        (ω : Filter ℕ) (𝓝 (|x-u| + |y-v| + |z-w|)) := by
    apply converges (K := 7) hr
    filter_upwards [large x, large y, large z, large u, large v, large w]
      with n hx hy hz hu hv hw
    exact (g n).metric x y z u v w hx hy hz hu hv hw
  let F (x y z : ℝ) : Cone D := {
    seq := fun n => (g n).f x y z
    bound := ⟨_, (metricLimit x y z 0 0 0).eventually_le_const
      (lt_add_one _)⟩ }
  let offset := fun n => (g n).shift
  have produce (A : ℕ → X) (φ : ℝ → ℝ → ℝ → ℝ)
      (h : ∀ n x y z, |x| ≤ R n → |y| ≤ R n → |z| ≤ R n →
        |(dist ((g n).f x y z) (A n) - offset n) / (g n).scale - φ x y z| ≤ 4/R n) :
      ∃ T : Cone.Terminal D offset,
        T.atStep = A ∧ ∀ x y z, T.value (F x y z) = φ x y z := by
    have t (x y z : ℝ) :
        Tendsto (fun n => (dist ((g n).f x y z) (A n) - offset n) / (g n).scale)
          (ω : Filter ℕ) (𝓝 (φ x y z)) := by
      apply converges (K := 4) hr
      filter_upwards [large x,large y,large z] with n hx hy hz
      exact h n x y z hx hy hz
    exact ⟨⟨A, _, (t 0 0 0).abs.eventually_le_const (lt_add_one _)⟩, rfl,
      fun x y z => (t x y z).limUnder_eq⟩
  obtain ⟨A,ha,va⟩ := produce (fun n => (g n).a) (fun x y z => x+y+z)
    fun n x y z i j k => ((g n).labels x y z i j k).1
  obtain ⟨B,hb,vb⟩ := produce (fun n => (g n).b) (fun x y z => x-y-z)
    fun n x y z i j k => ((g n).labels x y z i j k).2.1
  obtain ⟨C,hc,vc⟩ := produce (fun n => (g n).c) (fun x y z => y-x-z)
    fun n x y z i j k => ((g n).labels x y z i j k).2.2.1
  obtain ⟨E,he,ve⟩ := produce (fun n => (g n).d) (fun x y z => z-x-y)
    fun n x y z i j k => ((g n).labels x y z i j k).2.2.2
  refine ⟨D,rfl,rfl,rfl,⟨F,A.value,B.value,C.value,E.value,?_,A.lip,B.lip,C.lip,E.lip,
    ?_,va,vb,vc,ve⟩⟩
  · intro x y z u v w
    exact (metricLimit x y z u v w).limUnder_eq
  · intro p
    have t := (((A.limit p).add (B.limit p)).add (C.limit p)).add (E.limit p)
    have lower := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hr).neg
    rw [neg_zero] at lower
    refine le_of_tendsto_of_tendsto lower t (Eventually.of_forall fun n => ?_)
    simp only [Cone.Terminal.term,ha,hb,hc,he,← add_div]
    have l := (g n).lower (p.seq n)
    unfold sumDist at l
    refine l.trans (div_le_div_of_nonneg_right ?_ (D.pos n).le)
    unfold offset
    linarith

end Frame

theorem cone_flat_with {ω : Ultrafilter ℕ} (free : (ω : Filter ℕ) ≤ atTop)
    (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤) :
    ∃ D : ConeData X, D.ultra = ω ∧ Nonempty (Flat (Cone D)) := by
  obtain ⟨D,hD,_,_,a⟩ := Frame.integrate (R := fun n => ((n+1:ℕ) : ℝ))
      (fun n => (Frame.exists_frame fin inf (n+1) n.succ_pos).some)
      (fun n => Nat.cast_pos.mpr n.succ_pos)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) free
  exact ⟨D,hD,a⟩

theorem cone_flat (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤) :
    ∃ D : ConeData X, Nonempty (Flat (Cone D)) := by
  obtain ⟨D,_,h⟩ := cone_flat_with (Ultrafilter.of_le atTop) fin inf
  exact ⟨D,h⟩

end
end FourBalls
