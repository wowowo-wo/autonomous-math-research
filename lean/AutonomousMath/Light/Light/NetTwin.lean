import Light.NetLevels
import Light.TwinMetric

namespace Light.Twin
open Set UniformSpace Filter
variable (p : Plan)

/-- The endpoints of the actual stage edges, inside the metric on all vertices. -/
def level (j : ℕ) : Set (X p) :=
  {z | ∃ x y, E p j x y ∧ (x = z.val ∨ y = z.val)}

theorem level_data (j : ℕ) : (level p j).Finite ∧
    (level p j).ncard ≤ 2 * (edges p j).ncard := by
  have inj : Function.Injective (X.val (p:=p)) := fun _ _ h => X.ext h
  have hs : X.val '' (level p j) ⊆
      Prod.fst '' edges p j ∪ Prod.snd '' edges p j := by
    rintro _ ⟨z,⟨x,y,h,e|e⟩,rfl⟩
    · exact Or.inl ⟨(x,y),h,e⟩
    · exact Or.inr ⟨(x,y),h,e⟩
  have hf := ((edge_finite p j).image Prod.fst).union ((edge_finite p j).image Prod.snd)
  refine ⟨(hf.subset hs).of_finite_image inj.injOn,?_⟩
  rw [← ncard_image_of_injective (level p j) inj,two_mul]
  exact (ncard_le_ncard hs hf).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add (ncard_image_le (edge_finite p j)) (ncard_image_le (edge_finite p j))))

theorem level_mono : Monotone (level p) := by
  refine monotone_nat_of_le_succ ?_
  rintro j z ⟨x,y,h,hz⟩
  have hp := (p j).pos
  rcases hz with hx | hy
  · exact ⟨_,_,h.branch_step (Nat.zero_le _) (show 0 < 2*(p j).n by omega),
      Or.inl ((h.left 0).trans hx)⟩
  exact ⟨_,_,h.branch_step (Nat.zero_le _) (show 2*(p j).n-1 < 2*(p j).n by omega),
    Or.inr (by rw [Nat.sub_add_cancel (by omega),h.right];exact hy)⟩

theorem level_parent (j : ℕ) (x : X p) (hx : x ∈ level p (j+1)) :
    ∃ y ∈ level p j, dist x y ≤ 2 * d p j := by
  obtain ⟨u,v,h,hx⟩ := hx
  obtain ⟨a,b,e,hu,hv⟩ := parent h
  have ha : Near p a x.val (2*d p j) := hx.elim (fun g => g ▸ hu) (fun g => g ▸ hv)
  obtain ⟨r,hr,w⟩ := ha
  refine ⟨⟨a,e.live.1⟩,⟨a,b,e,.inl rfl⟩,?_⟩
  rw [dist_comm]
  exact (walk_le (u:=⟨a,e.live.1⟩) (v:=x) w).trans hr

theorem level_net (j : ℕ) (x : X p) : ∃ y ∈ level p j, dist x y ≤ 4 * d p j :=
  net_levels_bound (level p) (d p) (level_mono p) (fun z => incident z.property)
    (level_parent p) (shrink p) (dp p) j x

theorem compact : CompactSpace (Completion (X p)) := by
  apply net_compact
  intro ε hε
  obtain ⟨j,hj⟩ := ((decay p).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  change d p j < ε/4 at hj
  refine ⟨level p j,(level_data p j).1,fun x => ?_⟩
  obtain ⟨y,hy,hd⟩ := level_net p j x
  exact ⟨y,hy,by linarith⟩

theorem stage_cover (j : ℕ) :
    ∃ S : Set (Completion (X p)), S.Finite ∧ S.ncard ≤ 2 * (edges p j).ncard ∧
      ∀ x : Completion (X p), ∃ y ∈ S, dist x y ≤ 4 * d p j := by
  obtain ⟨hf,hc⟩ := level_data p j
  refine ⟨(fun z : X p => (z : Completion (X p))) '' level p j,hf.image _,
    (ncard_image_le hf).trans hc,fun x => ?_⟩
  obtain ⟨y,hy,hd⟩ := net_levels_closed hf (level_net p j) x
  exact ⟨_,mem_image_of_mem _ hy,hd⟩
end Light.Twin
