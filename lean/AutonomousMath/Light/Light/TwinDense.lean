import Light.TwinOpen
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

namespace Light.Twin
open Set Metric

/-- If witnesses occur in every nonempty open patch at every precision,
a dense set of fixed basepoints works at all precisions after allowing
a displacement small compared to the witness scale. No regularity of
the witness predicate is required. -/
theorem frequent_centers {B Y : Type*} [MetricSpace B] [CompleteSpace B] [MetricSpace Y]
    {U : Set B} (ho : IsOpen U) {f : U → Y} (hf : Continuous f)
    (W : ℕ → ℝ → Y → Prop)
    (h : ∀ V : Set U, IsOpen V → V.Nonempty → ∀ n : ℕ,
      ∃ w ∈ V, ∃ r : ℝ, 0 < r ∧ W n r (f w)) :
    Dense {z : U | ∀ n : ℕ, ∃ a : Y, ∃ r : ℝ, 0 < r ∧
      dist a (f z) < r/((n:ℝ)+1) ∧ W n r a} := by
  have : BaireSpace U := ho.baireSpace
  let S (n : ℕ) := {z : U | ∃ a : Y, ∃ r : ℝ, 0 < r ∧
    dist a (f z) < r/((n:ℝ)+1) ∧ W n r a}
  have op (n : ℕ) : IsOpen (S n) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨a,r,hr,hz,hw⟩
    exact ⟨{v | dist a (f v) < r/((n:ℝ)+1)},
      fun _ hv => ⟨a,r,hr,hv,hw⟩,
      isOpen_lt (continuous_const.dist hf) continuous_const,hz⟩
  have de (n : ℕ) : Dense (S n) := by
    apply dense_iff_inter_open.mpr
    intro V hV hv
    obtain ⟨w,hw,r,hr,hrw⟩ := h V hV hv n
    exact ⟨w,hw,f w,r,hr,by rw [dist_self];positivity,hrw⟩
  exact (dense_iInter_of_isOpen op de).mono fun _ hz n => mem_iInter.mp hz n

end Light.Twin
