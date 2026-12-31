import Light.TwinNeighborhood

namespace Light.Twin
open Set Metric
variable {B Y : Type*} [MetricSpace B] [MetricSpace Y]

/-- Choose a nearly extremal edge in the original units of the mesh.
The upper bound controls every route in the corresponding replacement. -/
theorem physical_edge (P : MeshSystem B) (hd : Dense P.vertices) (o : B)
    {R e : ℝ} (rp : 0 < R) (ep : 0 < e) {f : closedBall o R → Y} {L : NNReal}
    (hf : LipschitzWith L f) :
    ∃ j, P.good j ∧ P.d j < e ∧ P.ε j ≤ e ∧ ∃ K : ℝ, 0 ≤ K ∧ K ≤ (L:ℝ) ∧
    ∃ x y : closedBall o R, guarded (P.E j) (P.d j) o R x y ∧
      (K-e)*P.d j < dist (f x) (f y) ∧
      ∀ u v, guarded (P.E (j+1)) (P.d (j+1)) o R u v →
        dist (f u) (f v) ≤ K * P.d (j+1) := by
  obtain ⟨k,a,b,edge,hxy,sm,g⟩ := P.starting_edge hd o rp
  obtain ⟨N,nd,ne,_⟩ := P.restart edge hxy sm g
  have kp := P.level_pos k
  obtain ⟨K,hk,hb,hm⟩ := almost_max N hf
  obtain ⟨i,hj⟩ := hm _ (mul_pos ep kp)
  obtain ⟨l,good,small,fine⟩ := P.fine_after (k+i) e ep
  rw [Nat.add_assoc] at good small fine
  obtain ⟨x,y,xy,xyl⟩ := hj (i+l) (by omega)
  rw [ne] at xy
  rw [nd] at xyl
  have up : K / P.d k ≤ (L:ℝ) := by
    apply (div_le_iff₀ kp).mpr
    by_contra! big
    obtain ⟨m,hm'⟩ := hm _ (sub_pos.mpr big)
    obtain ⟨u,v,euv,gt⟩ := hm' m le_rfl
    rw [ne] at euv
    obtain ⟨_,route⟩ := P.replace _ u.val v.val euv.1 0 _ (sub_zero _)
    have dv : dist u v ≤ P.d (k+m) := by
      change dist u.val v.val ≤ _
      simpa [dist_comm] using route.prefix_bound route.ends.2
    rw [sub_sub_cancel,nd,mul_assoc,mul_div_cancel₀ _ kp.ne'] at gt
    exact gt.not_ge ((hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left dv L.coe_nonneg))
  refine ⟨_,good,small,fine,K / P.d k,div_nonneg hk kp.le,up,x,y,xy,?_,?_⟩
  · exact (show (K/P.d k-e)*P.d (k+(i+l)) =
        (K-e*P.d k)*(P.d (k+(i+l))/P.d k) by field_simp).trans_lt xyl
  intro u v huv
  have bd := hb (i+l+1)
  unfold bounded at bd
  rw [ne,nd,← Nat.add_assoc k (i+l) 1] at bd
  exact (bd u v huv).trans_eq (by ring)

end Light.Twin
