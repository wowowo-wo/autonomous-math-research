import OrbitRadius.Clique
import OrbitRadius.Deformation
import OrbitRadius.Exact

namespace OrbitRadius

variable {Q I : Type} {d : Mat Q} {r : Mat Bool} {k : I → (Q ≃ Q)}

theorem Bounds.cross_positive (c : Bounds r d) {R : ℝ} (ha : c.A ≤ 2*R)
    {f : Mat (Bool × Q)} (h : c.Fixed R f) (x y : Q) :
    min (r.d false true) R ≤ f.d (false,x) (true,y) := by
  apply le_trans _ (h (false,x) (true,y)).1
  exact min_le_min (le_add_of_nonneg_left (c.pn x y)) (c.limit_lo ha _ _).1

theorem Bounds.nerve [Finite I] [Nonempty I] (c : Bounds r d) {R : ℝ}
    (ha : c.A ≤ 2*R) (hm : c.M ≤ R) (hk : ∀ i, Iso d (k i)) :
    (∃ f, Realizes r d f ∧ c.Fixed R f ∧ Error r d f R ∧ Carries r k f) ↔
    Clique d (2*r.d false true) k := by
  constructor
  · rintro ⟨_,hf,_,_,h⟩
    exact h.clique hf.1
  intro h
  obtain ⟨b,hb⟩ := h.bridge hk
  have hf := hb.realizes b.internal hk
  refine ⟨c.center b.metric ha,c.feasible hf ha hm,c.image ha _,c.center_error _ ha hm,?_⟩
  intro i x
  exact c.keeps_center ha b.metric false true (k i) (hk i) x (hb i x)

end OrbitRadius
