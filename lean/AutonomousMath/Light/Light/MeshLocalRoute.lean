import Light.MeshReplace

namespace Light
open Set Metric
variable {X : Type*} [MetricSpace X]

/-- A directed edge is retained if the remaining radius at its start
can pay for the full edge. This condition passes to every replacement. -/
def guarded (E : X → X → Prop) (d : ℝ) (o : X) (R : ℝ)
    (u v : closedBall o R) := E u.val v.val ∧ dist u.val o + d ≤ R

namespace MeshRoute
variable {E : X → X → Prop} {a b d : ℝ} {x y : X} {S : Set (ℝ × X)}

theorem edge_first (h : MeshRoute E d a b x y S) :
    0 < d ∧ ∃ z, E x z ∧ dist x z ≤ d := by
  induction h with
  | edge e _ hp hd => exact ⟨hp,_,e,hd⟩
  | join _ _ ih _ => exact ih

theorem prefix_bound (h : MeshRoute E d a b x y S) {t : ℝ} {z : X} (hz : (t,z) ∈ S) :
    dist z x ≤ t - a := by
  have hh := h.control _ _ hz _ _ h.ends.1
  rwa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h.inside _ _ hz).1)] at hh

theorem bounded (h : MeshRoute E d a b x y S) {o : X} {R : ℝ}
    (guard : dist x o + (b-a) ≤ R) {t : ℝ} {z : X} (hz : (t,z) ∈ S) :
    z ∈ closedBall o R := by
  rw [mem_closedBall]
  linarith [dist_triangle z x o,h.prefix_bound hz,(h.inside _ _ hz).2]

/-- Restrict a route to a closed ball and divide the parameter by L ≤ 1.
No change of the ambient metric or of the trace points is required. -/
theorem rescale (h : MeshRoute E d a b x y S) {o : X} {R L : ℝ}
    (pos : 0 < L) (small : L ≤ 1) (guard : dist x o + (b-a) ≤ R)
    (hx : x ∈ closedBall o R) (hy : y ∈ closedBall o R) :
    ∃ T, MeshRoute (guarded E d o R) (d/L) (a/L) (b/L) ⟨x,hx⟩ ⟨y,hy⟩ T ∧
      ∀ t z, (t,z) ∈ S → ∀ hz : z ∈ closedBall o R, (t/L,⟨z,hz⟩) ∈ T := by
  induction h with
  | @edge a b x y e len hp le =>
    rw [len] at guard
    refine ⟨_, .edge ⟨e,guard⟩ (by rw [← sub_div,len]) (div_pos hp pos)
      (le.trans (le_div_self hp.le pos small)),?_⟩
    intro t z hz hz'
    simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at hz
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  | @join a b c x y z S T l r il ir =>
    have gl : dist x o + (b-a) ≤ R := by linarith [r.ordered]
    have gr : dist y o + (c-b) ≤ R := by
      linarith [dist_triangle y x o,l.prefix_bound l.ends.2]
    have hm := l.bounded gl l.ends.2
    obtain ⟨A,ha,ma⟩ := il gl hx hm
    obtain ⟨B,hb,mb⟩ := ir gr hm hy
    refine ⟨_,ha.join hb,?_⟩
    rintro t u (hu|hu) hu'
    · exact Or.inl (ma t u hu hu')
    · exact Or.inr (mb t u hu hu')
end MeshRoute

theorem Chain.last_mem {p q : X} {S : Set X} {r : ℝ} (h : Chain S r p q) : q ∈ S := by
  obtain ⟨hp,h⟩ := h
  induction h with
  | refl => exact hp
  | tail _ hab _ => exact hab.2

theorem Chain.restrict_to {p q : X} {S U : Set X} {r : ℝ} (h : Chain S r p q)
    (hs : S ⊆ U) :
    Chain (Subtype.val ⁻¹' S) r (⟨p,hs h.1⟩ : U) ⟨q,hs h.last_mem⟩ := by
  refine ⟨h.1,?_⟩
  obtain ⟨hp,h⟩ := h
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail ⟨hab.1,hab.2⟩

end Light
