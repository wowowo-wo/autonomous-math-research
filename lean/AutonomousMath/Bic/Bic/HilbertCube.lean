import Bic.Critical

/-! # The countable product embeds in the actual sphere with its metric topology -/
noncomputable section
open Set Filter Topology
namespace Bic
abbrev HilbertCube := ℕ → Icc (0:ℝ) 1

variable {δ : ℕ → ℝ} {X : Type*} [MetricSpace X]

def weighted (hp : ∀ i, 0 < δ i) (u : HilbertCube) : Box δ :=
  ⟨fun i => δ i*(u i).val,fun i => by
    rw [abs_of_nonneg (mul_nonneg (hp i).le (u i).property.1)]
    exact mul_le_of_le_one_right (hp i).le (u i).property.2⟩

lemma weighted_cont (hp : ∀ i, 0 < δ i) (i : ℕ) :
    Continuous (fun u : HilbertCube => (weighted hp u).val i) :=
  continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))

theorem box_embedding (hp : ∀ i, 0 < δ i) (hz : Tendsto δ atTop (𝓝 0))
    (f : Box δ → X) (hf : ∀ a b, dist (f a) (f b) = BoxGap a b) :
    IsClosedEmbedding (f ∘ weighted hp) := by
  have hc : Continuous (f ∘ weighted hp) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually
      (gt_mem_nhds (show 0 < ε/4 by linarith)))
    have hsmall : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range N,
        dist ((weighted hp y).val j) ((weighted hp x).val j) < ε/2 := by
      rw [Finset.eventually_all]
      intro j _
      exact Metric.tendsto_nhds.mp (weighted_cont hp j).continuousAt _ (by linarith)
    filter_upwards [hsmall] with y hy
    simp only [Function.comp_apply,hf,BoxGap]
    refine lt_of_le_of_lt (ciSup_le ?_) (show ε/2 < ε by linarith)
    intro j
    rcases lt_or_ge j N with hj|hj
    · simpa only [Real.dist_eq] using (hy j (Finset.mem_range.mpr hj)).le
    have h₁ : δ j < ε/4 := hN j hj
    exact (abs_sub _ _).trans ((add_le_add ((weighted hp y).property j)
      ((weighted hp x).property j)).trans (by linarith))
  apply hc.isClosedEmbedding
  intro x y he
  simp only [Function.comp_apply] at he
  have hd := hf (weighted hp x) (weighted hp y)
  rw [he,dist_self] at hd
  obtain ⟨r,hr⟩ := hz.bddAbove_range
  funext j
  have hj := le_BoxGap (fun i => hr (mem_range_self i)) (weighted hp x) (weighted hp y) j
  rw [← hd] at hj
  exact Subtype.ext (mul_left_cancel₀ (hp j).ne' (sub_eq_zero.mp (abs_nonpos_iff.mp hj)))

theorem sphere_embedding {o : X} (hp : ∀ i, 0 < δ i) (hz : Tendsto δ atTop (𝓝 0))
    (f : Box δ → X) (ho : ∀ a, dist (f a) o = 1)
    (hf : ∀ a b, dist (f a) (f b) = BoxGap a b) :
    ∃ g : HilbertCube → Metric.sphere o 1, IsClosedEmbedding g := by
  let p : Box δ → Metric.sphere o 1 := fun u => ⟨f u,ho u⟩
  exact ⟨_,box_embedding hp hz p hf⟩

end Bic
