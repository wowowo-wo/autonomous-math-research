import ProductBarycenters.Sum
import ProductBarycenters.TightSum

namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem Relay.prescribe (hd : Space d) (hx : Relay d) (μ : Law X) (x : X) :
    Doss d μ x ↔ ∃ b, CouplingBar d b ∧ b μ = x := by
  constructor
  swap
  · rintro ⟨b,hb,rfl⟩
    exact hb.doss μ
  intro h
  obtain ⟨p,q,hz,hp,_,hl⟩ := hx μ x 0 0 le_rfl le_rfl (fun u => by simpa using h u)
  have hb : Bar d (fun ν => p ν 0) := by
    refine ⟨?_,fun z => (hz z).1⟩
    intro α β
    simpa using (le_add_of_nonneg_right (abs_nonneg _)).trans (hl α β 0 0)
  exact ⟨_,hb.coupling hd,hp⟩

/-- Finite iterated sums of at least one nontrivial hyperconvex metric space. -/
inductive Block : {X : Type} → (X → X → ℝ) → Prop
  | one {X : Type} [Nontrivial X] {d : X → X → ℝ} (hd : Space d)
      (sd : Separated d) (hx : Hyperconvex d) : Block d
  | pair {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}
      (h : Block d) (k : Block e) : Block (addDist d e)

theorem Block.data (h : Block d) : Space d ∧ Separated d ∧ Relay d ∧ SmallStep d ∧ Nontrivial X := by
  induction h with
  | @one Z _ _ hd sd hx =>
    have hi : Injective _ := hyper_injective hd sd hx
    refine ⟨hd,sd,relay_of_injective hd hi,?_,inferInstance⟩
    intro r hr
    obtain ⟨x,y,hxy⟩ := exists_pair_ne Z
    obtain ⟨z,hz,hzr⟩ := smaller hd hi sd x y hxy hr
    exact ⟨x,z,hz,hzr⟩
  | pair _ _ hx hy =>
    obtain ⟨hd,sd,rx,mx,nx⟩ := hx
    obtain ⟨he,se,ry,_,ny⟩ := hy
    exact ⟨hd.add he,separated_add hd he sd se,rx.add hd he ry,small_add he mx,inferInstance⟩

theorem Block.prescribe (h : Block d) (μ : Law X) (x : X) :
    Doss d μ x ↔ ∃ b, CouplingBar d b ∧ b μ = x :=
  h.data.2.2.1.prescribe h.data.1 μ x

end Split
