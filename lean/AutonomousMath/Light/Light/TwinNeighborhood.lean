import Light.TwinOpen

namespace Light.Twin

open Set Metric
variable {B Y : Type*} [MetricSpace B] [MetricSpace Y] {U : Set B}

/-- A restart keeps the ratio between the transverse span and the
physical edge scale. The ratio matters when the starting ball shrinks. -/
theorem local_mesh (P : MeshSystem B) (hd : Dense P.vertices) (ho : IsOpen U)
    {V : Set U} (vo : IsOpen V) (vn : V.Nonempty) :
    ∃ (o : B) (r : ℝ) (N : MeshSystem (closedBall o r)) (i : closedBall o r → U) (s : ℝ),
      Isometry i ∧ (∀ z, i z ∈ V) ∧ 0 < s ∧ N.τ / s = P.τ ∧
      ∀ j x y, N.E j x y → dist x y ≤ N.d j * s := by
  obtain ⟨z,hz⟩ := vn
  obtain ⟨R,hr,hR⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds z.property)
  obtain ⟨T,ht,hT⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds hz)
  let r := min R T / 2
  have rp : 0 < r := half_pos (lt_min hr ht)
  have rR : r < R := (half_lt_self (lt_min hr ht)).trans_le (min_le_left _ _)
  have rT : r < T := (half_lt_self (lt_min hr ht)).trans_le (min_le_right _ _)
  obtain ⟨k,x,y,e,hxy,sm,g⟩ := P.starting_edge hd z.val rp
  obtain ⟨N,nd,ne,nt,_⟩ := P.restart e hxy sm g
  let i : closedBall z.val r → U := fun w =>
    ⟨w.val,hR (mem_ball.mpr ((mem_closedBall.mp w.property).trans_lt rR))⟩
  have kp := P.level_pos k
  refine ⟨z.val,r,N,i,P.d k,fun _ _ => rfl,fun w => hT (mem_ball.mpr ?_),kp,?_,?_⟩
  · exact (mem_closedBall.mp w.property).trans_lt rT
  · rw [nt,mul_div_cancel_right₀ _ kp.ne']
  intro j a b hab
  rw [ne] at hab
  rw [nd,div_mul_cancel₀ _ kp.ne']
  obtain ⟨_,route⟩ := P.replace _ a.val b.val hab.1 0 _ (sub_zero _)
  change dist a.val b.val ≤ _
  simpa [dist_comm] using route.prefix_bound route.ends.2

theorem restrict_controls {D : Type*} [MetricSpace D] {i : D → U} (hi : Isometry i)
    {f : U → Y} {C : ℝ} (h : Controls f C) : Controls (f ∘ i) C := by
  intro r hp E hD a b ch
  rw [← hi.dist_eq]
  exact h r hp E hD _ _ ⟨ch.1,ch.2.lift i (fun s t w =>
    ⟨by rw [hi.dist_eq];exact w.1,w.2⟩)⟩

end Light.Twin
