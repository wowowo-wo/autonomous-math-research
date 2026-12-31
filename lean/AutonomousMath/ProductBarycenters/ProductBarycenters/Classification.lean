import ProductBarycenters.Prescribe
import ProductBarycenters.Motion
import ProductBarycenters.Rigidity
import ProductBarycenters.Coupling
import ProductBarycenters.Hyper

namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem prescribe_coupled (hd : Space d) (he : Space e) (ix : Injective d) (iy : Injective e)
    (μ : Law (X × Y)) (z : X × Y) :
    Doss (addDist d e) μ z ↔ ∃ b, CouplingBar (addDist d e) b ∧ b μ = z := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := (prescribe hd he ix iy μ z).mp h
    exact ⟨b,hb.coupling (hd.add he),rfl⟩
  rintro ⟨b,hb,rfl⟩
  exact hb.doss μ

theorem tight_if_fixed [Nontrivial X] (hd : Space d) (he : Space e) (sd : Separated d)
    (ix : Injective d) (iy : Injective e)
    (h : ∀ b, Bar (addDist d e) b → ∀ (x : X) (ν : Law Y), (b (ν.push (Prod.mk x))).1 = x) :
    Tight e := by
  intro ν v r hr
  by_contra! hr'
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨u,hne,hxu⟩ := smaller hd ix sd x y hxy hr'
  let μ := ν.push (Prod.mk x)
  have hx (w : X) : d u w ≤ (μ.push Prod.fst).avg (fun z => d z w) + r := by
    simp only [μ,Law.push_push,Law.push_const,atom]
    linarith [hd.tri u x w,hd.symm x u]
  have hy (w : Y) : r + e v w ≤ (μ.push Prod.snd).avg (fun z => e z w) := hr w
  obtain ⟨b,hb,hz⟩ := transfer hd he ix iy μ u v hr'.le hx hy
  exact hne ((h b hb x ν).symm.trans (congrArg Prod.fst hz))

theorem rigid_iff [Nontrivial X] [Nontrivial Y] (hd : Space d) (he : Space e)
    (sd : Separated d) (se : Separated e) (ix : Injective d) (iy : Injective e) :
    Rigid d e ↔ Tight d ∧ Tight e := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => tight_rigid hd he sd se h.1 h.2⟩
  · apply tight_if_fixed he hd se iy ix
    intro b hb y ν
    obtain ⟨f,g,_,hg,hfg⟩ := h _ (hb.flip he hd)
    have hxy := congrArg Prod.snd (hfg (ν.push fun x => (x,y)))
    simpa [flipBar,Law.push_push,hg.2] using hxy
  apply tight_if_fixed hd he sd ix iy
  intro b hb x ν
  obtain ⟨f,g,hf,_,hfg⟩ := h b hb
  simp [hfg,Law.push_push,hf.2]
end Split
