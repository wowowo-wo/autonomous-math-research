import Light.TwinSamples
import Light.TwinDense

namespace Light.Twin
open Set Metric UniformSpace
variable {B Y : Type*} [MetricSpace B] [MetricSpace Y] {U : Set B}

theorem patch_samples (P : MeshSystem B) (hd : Dense P.vertices) (rows : Rows P)
    (ho : IsOpen U) {f : U → Y} {L : NNReal} (hf : LipschitzWith L f)
    {V : Set U} (vo : IsOpen V) (vn : V.Nonempty) {e : ℝ} (ep : 0 < e) :
    ∃ w ∈ V, ∃ r : ℝ, 0 < r ∧ r < e ∧ Samples f L e r (f w) := by
  obtain ⟨z,hz⟩ := vn
  obtain ⟨R,hr,hR⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds z.property)
  obtain ⟨T,ht,hT⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds hz)
  let r := min R T / 2
  have rp : 0 < r := half_pos (lt_min hr ht)
  have rR : r < R := (half_lt_self (lt_min hr ht)).trans_le (min_le_left _ _)
  have rT : r < T := (half_lt_self (lt_min hr ht)).trans_le (min_le_right _ _)
  let i : closedBall z.val r → U := fun w =>
    ⟨w.val,hR (mem_ball.mpr ((mem_closedBall.mp w.property).trans_lt rR))⟩
  have hi : Isometry i := fun _ _ => rfl
  have lip : LipschitzWith L (f ∘ i) := by simpa using hf.comp hi.lipschitzWith
  obtain ⟨w,t,tp,ts,K,kp,kl,b,q,lo,up,cap,ds⟩ := ball_samples P hd rows z.val rp ep lip
  exact ⟨i w,hT (mem_ball.mpr ((mem_closedBall.mp w.property).trans_lt rT)),
    t,tp,ts,K,kp,kl,b,i ∘ q,lo,up,cap,ds⟩

def Repeated (f : U → Y) (L : ℝ) (z : Y) : Prop :=
  ∀ n : ℕ, ∃ a : Y, ∃ r : ℝ, 0 < r ∧ dist a z < r/((n:ℝ)+1) ∧
    r < 1/((n:ℝ)+1) ∧ Samples f L (1/((n:ℝ)+1)) r a

theorem repeated_rows [CompleteSpace B] (P : MeshSystem B) (hd : Dense P.vertices)
    (rows : Rows P) (ho : IsOpen U) {f : U → Y} {L : NNReal} (hf : LipschitzWith L f) :
    Dense {w : U | Repeated f L (f w)} :=
  frequent_centers ho hf.continuous
    (fun n r a => r < 1/((n:ℝ)+1) ∧ Samples f L (1/((n:ℝ)+1)) r a)
    fun _ vo vn _ => patch_samples P hd rows ho hf vo vn (by positivity)

end Light.Twin
