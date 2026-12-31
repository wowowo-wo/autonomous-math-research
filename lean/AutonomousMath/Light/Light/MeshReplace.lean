import Light.MeshRoute

namespace Light
open Set
variable {X : Type*} [MetricSpace X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A metric formulation of edge replacement inside the completed space.
Joint smallness of mesh and chain ratio is needed only along the indicated rounds. -/
structure MeshSystem (X : Type*) [MetricSpace X] where
  E : ℕ → X → X → Prop
  d : ℕ → ℝ
  source : X
  target : X
  start : ∃ S, MeshRoute (E 0) (d 0) 0 1 source target S
  replace : ∀ j x y, E j x y → ∀ a b : ℝ, b-a = d j →
    ∃ T, MeshRoute (E (j+1)) (d (j+1)) a b x y T
  τ : ℝ
  pos : 0 < τ
  good : ℕ → Prop
  ε : ℕ → ℝ
  fine : ∀ r : ℝ, 0 < r → ∃ j, good j ∧ d j < r ∧ ε j ≤ r
  transverse : ∀ j, good j → ∀ x y, E j x y → ∀ a b : ℝ, b-a = d j →
    ∃ S p q, Chain S (ε j * d j) p q ∧ τ * d j ≤ dist p q ∧
      ∀ z ∈ S, ∃ T, MeshRoute (E (j+1)) (d (j+1)) a b x y T ∧ ((a+b)/2,z) ∈ T

namespace MeshSystem
variable (M : MeshSystem X) {C : ℝ} {f : X → Y}

def selected (C : ℝ) (j : ℕ) := M.good j ∧ M.ε j ≤ M.τ / (2*C)

theorem small (hc : 0 < C) (r : ℝ) (hr : 0 < r) :
    ∃ j, M.selected C j ∧ M.d j < r := by
  have := M.pos
  obtain ⟨j, hj, dl, el⟩ := M.fine (min r (M.τ / (2*C))) (by positivity)
  exact ⟨j, ⟨hj,el.trans (min_le_right _ _)⟩,dl.trans_le (min_le_left _ _)⟩

def defect (f : X → Y) (C : ℝ) (j : ℕ) (T : Set (ℝ × X)) (t : ℝ) : Prop :=
  ∃ a b x y z, a ≤ t ∧ t ≤ b ∧ b-a = M.d j ∧ (a,x) ∈ T ∧ (b,y) ∈ T ∧
    ((a+b)/2,z) ∈ T ∧ M.τ * M.d j / (4*C) < dist (f z) ((1/2 : ℝ) • (f x + f y))

theorem step (hc : 0 < C) (light : Controls f C) (j : ℕ)
    {a b : ℝ} {x y : X} {S : Set (ℝ × X)} (h : MeshRoute (M.E j) (M.d j) a b x y S) :
    ∃ T, MeshRoute (M.E (j+1)) (M.d (j+1)) a b x y T ∧ S ⊆ T ∧
      (M.selected C j → ∀ t ∈ Icc a b, M.defect f C j T t) := by
  induction h with
  | @edge a b x y e len l le =>
    by_cases g : M.selected C j
    · obtain ⟨U,p,q,ch,sep,paths⟩ := M.transverse j g.1 x y e a b len
      have hle : M.ε j * M.d j ≤ M.τ * M.d j / (2*C) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right g.2 l.le
      have ch' : Chain U (M.τ * M.d j / (2*C)) p q :=
        ⟨ch.1, Relation.ReflTransGen.mono (fun _ _ hp => ⟨hp.1.trans hle, hp.2⟩) _ _ ch.2⟩
      obtain ⟨z,hz,err⟩ := escape_ball light hc M.pos l ch' sep ((1/2 : ℝ) • (f x + f y))
      obtain ⟨T,r,mid⟩ := paths z hz
      exact ⟨T,r,insert_subset r.ends.1 (singleton_subset_iff.mpr r.ends.2),
        fun _ _ ht => ⟨a,b,x,y,z,ht.1,ht.2,len,r.ends.1,r.ends.2,mid,err⟩⟩
    obtain ⟨T,r⟩ := M.replace j x y e a b len
    exact ⟨T,r,insert_subset r.ends.1 (singleton_subset_iff.mpr r.ends.2),
      fun hg => (g hg).elim⟩
  | @join a b c x y z S T _ _ il ir =>
    obtain ⟨U,l,sl,dl⟩ := il
    obtain ⟨V,r,sr,dr⟩ := ir
    refine ⟨U ∪ V,l.join r,union_subset_union sl sr,?_⟩
    intro hg t ht
    rcases le_total t b with tb|tb
    · obtain ⟨u,v,p,q,w,hu,hv,len,hp,hq,hw,err⟩ := dl hg t ⟨ht.1,tb⟩
      exact ⟨u,v,p,q,w,hu,hv,len,Or.inl hp,Or.inl hq,Or.inl hw,err⟩
    obtain ⟨u,v,p,q,w,hu,hv,len,hp,hq,hw,err⟩ := dr hg t ⟨tb,ht.2⟩
    exact ⟨u,v,p,q,w,hu,hv,len,Or.inr hp,Or.inr hq,Or.inr hw,err⟩

end MeshSystem
end Light
