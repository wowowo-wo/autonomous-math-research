import ProductBarycenters.Classification
import ProductBarycenters.CoupledRigidity
import ProductBarycenters.Examples

namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem coupled_iff [Nontrivial X] [Nontrivial Y] (hd : Space d) (he : Space e)
    (sd : Separated d) (se : Separated e) (ix : Injective d) (iy : Injective e) :
    CoupledRigid d e ↔ Tight d ∧ Tight e := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => tight_coupledRigid hd he sd se h.1 h.2⟩
  · apply tight_if_fixed he hd se iy ix
    intro b hb y ν
    obtain ⟨f,g,_,hg,hfg⟩ := h _ ((hb.flip he hd).coupling (hd.add he))
    have hxy := congrArg Prod.snd (hfg (ν.push fun x => (x,y)))
    simpa [flipBar,Law.push_push,hg.2] using hxy
  apply tight_if_fixed hd he sd ix iy
  intro b hb x ν
  obtain ⟨f,g,hf,_,hfg⟩ := h b (hb.coupling (hd.add he))
  simp [hfg,Law.push_push,hf.2]

theorem hyper_product [Nontrivial X] [Nontrivial Y] (hd : Space d) (he : Space e)
    (sd : Separated d) (se : Separated e) (hx : Hyperconvex d) (hy : Hyperconvex e) :
    (∀ μ z, Doss (addDist d e) μ z ↔ ∃ b, CouplingBar (addDist d e) b ∧ b μ = z) ∧
    (CoupledRigid d e ↔ Tight d ∧ Tight e) := by
  have ix : Injective d := hyper_injective hd sd hx
  have iy : Injective e := hyper_injective he se hy
  exact ⟨prescribe_coupled hd he ix iy,coupled_iff hd he sd se ix iy⟩
end Split
