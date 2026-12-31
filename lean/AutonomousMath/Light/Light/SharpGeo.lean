import Light.SharpParam
import Light.RadialTheorem

namespace Light.Sharp
open Set

variable {X : Type*} [MetricSpace X]

theorem shortest [CompactSpace X] (x y : X)
    (h : ∀ ε : ℝ, dist x y < ε → ∃ s, s < ε ∧ dist x y ≤ s ∧ Traces x y s) :
    Traces x y (dist x y) := by
  let D := dist x y
  let A : Set (ℝ → X) := {f | LipschitzWith 1 f} ∩ {f | f 0 = x}
  have ha : IsCompact A := ((isClosed_setOfPred_lipschitzWith 1).inter
    (isClosed_eq (continuous_apply 0) continuous_const)).isCompact
  have hn : A.Nonempty := ⟨fun _ => x,(LipschitzWith.const x).weaken zero_le_one,rfl⟩
  obtain ⟨f,hf,hmin⟩ := ha.exists_isMinOn hn
    (f := fun f => dist (f D) y) (((continuous_apply D).dist continuous_const).continuousOn)
  refine ⟨f,hf.1,hf.2,?_⟩
  change f D = y
  by_contra hn'
  have hp := dist_pos.mpr hn'
  obtain ⟨s,hs,hds,g,hg,hg0,hgs⟩ := h (D + dist (f D) y) (lt_add_of_pos_right D hp)
  have hm : dist (f D) y ≤ dist (g D) y := hmin (show g ∈ A from ⟨hg,hg0⟩)
  have hx := hg.dist_le_mul D s
  change D ≤ s at hds
  rw [hgs,NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hds)] at hx
  linarith

theorem Traces.minimizing {x y : X} {f : ℝ → X} (hf : LipschitzWith 1 f)
    (hx : f 0 = x) (hy : f (dist x y) = y)
    (a : ℝ) (ha : a ∈ Icc 0 (dist x y)) (b : ℝ) (hb : b ∈ Icc 0 (dist x y)) :
    dist (f a) (f b) = dist a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm,dist_comm a]
    exact this b hb a ha (le_of_not_ge hab)
  have h1 := hf.dist_le_mul 0 a
  have h2 := hf.dist_le_mul b (dist x y)
  rw [hx,NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ha.1)] at h1
  rw [hy,NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hb.2)] at h2
  refine le_antisymm (by simpa using hf.dist_le_mul a b) ?_
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab)]
  linarith [dist_triangle x (f a) y,dist_triangle (f a) (f b) y]

theorem geodesic_net {S : Set P} (c : Linked S) {F : P → Net S}
    (hF : ∀ u : Net S, F u.val = u) :
    letI := netMetric c
    Respects S F → CompactSpace (Net S) → Geodesic (Net S) := by
  let _ := netMetric c
  intro hf hc x y
  have hex (ε : ℝ) (he : dist x y < ε) : ∃ s, s < ε ∧ dist x y ≤ s ∧ Traces x y s := by
    change sInf {s | Route S x.val y.val s} < ε at he
    obtain ⟨s,hs,hs'⟩ := exists_lt_of_csInf_lt (show {s | Route S x.val y.val s}.Nonempty
      from c _ x.mem _ y.mem) he
    have ht := Route.trace hf hs
    rw [hF,hF] at ht
    exact ⟨s,hs',cost_le hs,ht⟩
  obtain ⟨f,h,hx,hy⟩ := shortest x y hex
  exact ⟨f,hx,hy,Traces.minimizing h hx hy⟩

end Light.Sharp
