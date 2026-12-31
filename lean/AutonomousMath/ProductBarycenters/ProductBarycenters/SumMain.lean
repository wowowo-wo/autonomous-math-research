import ProductBarycenters.Blocks
namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem Block.second (hx : Block d) (hy : Block e) (h : CoupledRigid d e) : Tight e := by
  intro ν v r hr
  by_contra! hr'
  obtain ⟨hd,_,_,sm,_⟩ := hx.data
  obtain ⟨x,u,hne,hxu⟩ := sm r hr'
  let μ := ν.push (Prod.mk x)
  have hf : Doss (addDist d e) μ (u,v) := by
    rintro ⟨w,z⟩
    simp only [μ,Law.push,addDist]
    rw [ν.add (fun _ => d x w) (fun y => e y z),Law.const]
    linarith [hd.tri u x w,hd.symm x u,hr z]
  obtain ⟨b,hb,hpt⟩ := ((hx.pair hy).prescribe μ _).mp hf
  obtain ⟨f,g,hf',_,hfg⟩ := h b hb
  have hrow : (b μ).1 = x := by simp [μ,hfg,Law.push_push,hf'.2]
  exact hne (hrow.symm.trans (congrArg Prod.fst hpt))

theorem Block.rigidity (hx : Block d) (hy : Block e) :
    CoupledRigid d e ↔ Tight d ∧ Tight e := by
  constructor
  · intro h
    have h' : CoupledRigid e d := by
      intro b hb
      have hs := (h _ hb.flip).flip
      simpa [Law.push_push] using hs
    exact ⟨hy.second hx h',hx.second hy h⟩
  rintro ⟨tx,ty⟩
  obtain ⟨hd,sd,_,_,_⟩ := hx.data
  obtain ⟨he,se,_,_,_⟩ := hy.data
  exact tight_coupledRigid hd he sd se tx ty

theorem sum_main (hx : Block d) (hy : Block e) :
    (∀ μ z, Doss (addDist d e) μ z ↔ ∃ b, CouplingBar (addDist d e) b ∧ b μ = z) ∧
    (CoupledRigid d e ↔ Tight (addDist d e)) ∧
    (Tight (addDist d e) ↔ Tight d ∧ Tight e) := by
  obtain ⟨hd,_,_,_,_⟩ := hx.data
  obtain ⟨he,_,_,_,_⟩ := hy.data
  exact ⟨(hx.pair hy).prescribe,(hx.rigidity hy).trans (tight_add hd he).symm,tight_add hd he⟩
end Split
