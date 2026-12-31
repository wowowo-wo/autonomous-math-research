import Light.RadialTheorem
import Mathlib.Topology.MetricSpace.Completion

namespace Light
open Set UniformSpace

variable {X : Type*} [MetricSpace X]

theorem net_compact
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : Set X, S.Finite ∧ ∀ x, ∃ y ∈ S, dist x y ≤ ε) :
    CompactSpace (Completion X) := by
  have ht : TotallyBounded (univ : Set X) := by
    refine Metric.totallyBounded_iff.mpr fun ε he => ?_
    obtain ⟨S,hS,hs⟩ := h (ε/2) (by positivity)
    refine ⟨S,hS,fun x _ => ?_⟩
    obtain ⟨y,hy,hd⟩ := hs x
    exact mem_iUnion₂.mpr ⟨y,hy,Metric.mem_ball.mpr (by linarith)⟩
  have hu := (ht.image (Completion.uniformContinuous_coe X)).closure
  rw [image_univ, Completion.denseRange_coe.closure_range] at hu
  exact isCompact_univ_iff.mp (isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hu,isComplete_univ⟩)

namespace Nets

theorem sum_bound (f : ℕ → X) (n : ℕ) (r : ℝ)
    (step : ∀ i < n, dist (f i) (f (i+1)) ≤ r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) :
    dist (f i) (f j) ≤ (j:ℝ)*r - (i:ℝ)*r := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith [dist_triangle (f i) (f j) (f (j+1)), step j hj, ih (by omega)]

def paths (x y : X) (ε : ℝ) : Set (ℝ → X) :=
  {g | dist x (g 0) ≤ ε} ∩ {g | dist (g (dist x y)) y ≤ ε} ∩
  {g | ∀ a ∈ Icc 0 (dist x y), ∀ b ∈ Icc a (dist x y), dist (g a) (g b) ≤ b - a + ε}

theorem paths_closed (x y : X) (ε : ℝ) : IsClosed (paths x y ε) := by
  refine ((isClosed_le (continuous_const.dist (continuous_apply 0)) continuous_const).inter
    (isClosed_le ((continuous_apply (dist x y)).dist continuous_const) continuous_const)).inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_le ((continuous_apply a).dist (continuous_apply b))
      continuous_const

theorem paths_mono (x y : X) {δ ε : ℝ} (h : δ ≤ ε) : paths x y δ ⊆ paths x y ε := by
  rintro f ⟨⟨h₁,h₂⟩,h₃⟩
  exact ⟨⟨h₁.trans h,h₂.trans h⟩,fun a ha b hb => (h₃ a ha b hb).trans (by gcongr)⟩

theorem paths_limit [CompactSpace X] (x y : X)
    (h : ∀ ε : ℝ, 0 < ε → (paths x y ε).Nonempty) :
    (paths x y 0).Nonempty := by
  let S := fun ε : Set.Ioi (0:ℝ) => paths x y ε.1
  have hd : Directed (· ⊇ ·) S := by
    intro a b
    exact ⟨⟨min a.1 b.1,mem_Ioi.mpr (lt_min (mem_Ioi.mp a.2) (mem_Ioi.mp b.2))⟩,paths_mono x y (min_le_left _ _),
      paths_mono x y (min_le_right _ _)⟩
  have hc : ∀ i, IsClosed (S i) := fun i => paths_closed x y i.1
  have : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1,mem_Ioi.mpr one_pos⟩⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd (fun i => h i.1 i.2) (fun i => (hc i).isCompact) hc
  have hh (ε : ℝ) (he : 0 < ε) : f ∈ paths x y ε := mem_iInter.mp hf ⟨ε,he⟩
  refine ⟨f,⟨?_,
    ?_⟩,fun a ha b hb => ?_⟩
  · change dist x (f 0) ≤ 0
    exact le_of_forall_pos_le_add fun ε he => by rw [zero_add]; exact (hh ε he).1.1
  · change dist (f (dist x y)) y ≤ 0
    exact le_of_forall_pos_le_add fun ε he => by rw [zero_add]; exact (hh ε he).1.2
  rw [add_zero]
  exact le_of_forall_pos_le_add fun ε he => (hh ε he).2 a ha b hb
end Nets
end Light
