import Light.TwinSteps
import Light.NetGeodesic
import Light.NetTwin
namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

open Filter UniformSpace

theorem geodesic (p : Plan) : Geodesic (Completion (X p)) := by
  let _ := compact p
  apply net_geodesic
  intro ε hε u v
  have h : sInf {r | Walk p u.val v.val r} < dist u v + ε :=
    show dist u v < _ from lt_add_of_pos_right _ hε
  obtain ⟨s,g,hs⟩ := exists_lt_of_csInf_lt (show {r | Walk p u.val v.val r}.Nonempty
    from linked u v) h
  obtain ⟨k,hk,hle⟩ := ((Walk.steps g).and ((decay p).eventually (gt_mem_nhds hε))).exists
  rw [pt_val,pt_val] at hk
  obtain ⟨n,f,h0,hn,hstep,hcost⟩ := hk
  exact ⟨n,f,d p k,dp p _,le_of_lt hle,h0,hn,hstep,hcost.trans_le hs.le⟩

end
end Light.Twin
