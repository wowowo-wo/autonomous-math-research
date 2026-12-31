import Light.SharpGeo
import Light.SharpRealization
import Light.SharpLight

namespace Light
open Sharp

/-- Sharpness of the exponential length dependence, using one binary tree
with a horizontal base. Its natural path metric is constructed in SharpPaths. -/
theorem radial_sharpness (m : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X),
      letI := borel X
      letI : BorelSpace X := ⟨rfl⟩
      Nontrivial X ∧ CompactSpace X ∧ Geodesic X ∧ LinearLength X (((m:ℝ)+1)*2) ∧
      ∃ o : X, ∀ C : ℝ, Controls (dist o) C → (2:ℝ)^m - 1 ≤ C := by
  let X := Net (tree m 0)
  let _ := netMetric (tree_linked m 0)
  have hn := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := m)
  let x : X := ⟨(0,1),base_mem m 0 0 ⟨by linarith,by linarith⟩⟩
  let y : X := ⟨(1,1),base_mem m 0 1 ⟨by linarith,by linarith⟩⟩
  have hxy : x ≠ y := by
    intro h
    have he : (0:ℝ) = 1 := congrArg (fun v : X => v.val.1) h
    exact zero_ne_one he
  obtain ⟨F,he,hf⟩ := realize (tree_linked m 0) ⟨x.val,x.mem⟩
  exact ⟨X,netMetric (tree_linked m 0),⟨x,y,hxy⟩,tree_compact m 0,
    geodesic_net (tree_linked m 0) he hf (tree_compact m 0),tree_bound m 0,leaves_obstruct m 0⟩

end Light
