import Hierarchy.Region

namespace Hierarchy
variable {V : Type*} {G : SimpleGraph V} {W U S Z : Finset V} {x : V}

theorem hood_mem : x ∈ hood G W U ↔ x ∈ W ∧ (x ∈ U ∨ ∃ y ∈ U, G.Adj y x) := by
  classical
  simp only [hood, Finset.mem_filter]

theorem sub_hood (G : SimpleGraph V) (W U : Finset V) (a : U ⊆ W) : U ⊆ hood G W U :=
  fun _ hu => hood_mem.mpr ⟨a hu,.inl hu⟩

theorem hood_sub (G : SimpleGraph V) (W U : Finset V) : hood G W U ⊆ W :=
  fun _ a => (hood_mem.mp a).1

theorem hood_union [DecidableEq V] (G : SimpleGraph V) (W U Z : Finset V) :
    hood G W (U ∪ Z) = hood G W U ∪ hood G W Z := by
  ext y
  simp only [Finset.mem_union, hood_mem]
  grind

theorem Piece.boundary [DecidableEq V] (h : Piece G (W \ S) U) :
    hood G W U ⊆ U ∪ S := by
  intro y hy
  obtain ⟨hw,hm⟩ := hood_mem.mp hy
  apply Finset.mem_union.mpr
  by_cases hs : y ∈ S
  · exact .inr hs
  left
  rcases hm with hu|⟨v,hv,e⟩
  · exact hu
  exact h.closed v hv y (Finset.mem_sdiff.mpr ⟨hw,hs⟩) e

theorem Together.side [DecidableEq V] (h : Together G U) (a : U ⊆ W)
    (d : Disjoint U (hood G W Z \ Z)) : U ⊆ Z ∨ Disjoint U Z := by
  by_cases dz : Disjoint U Z
  · exact .inr dz
  obtain ⟨x,hx,zx⟩ := Finset.not_disjoint_iff.mp dz
  have cl : ClosedIn G U Z := by
    intro y hy v hv he
    by_contra hvz
    exact Finset.disjoint_left.mp d hv (Finset.mem_sdiff.mpr
      ⟨hood_mem.mpr ⟨a hv,.inr ⟨y,hy,he⟩⟩,hvz⟩)
  exact .inl fun y hy => cl.follow zx (h x hx y hy)

theorem Together.shared (h : Together G U) (ne : U.Nonempty) (s : U ⊆ W) (r : V → ℕ) :
    ∃ v ∈ U, ∀ x ∈ U, v ∈ hubs G W r x := by
  obtain ⟨v,hv,least⟩ := Finset.exists_min_image U r ne
  exact ⟨v,hv,fun x hx => hubs_mem.mpr ⟨s hv,(h x hx v hv).mono fun y hy =>
    Finset.mem_filter.mpr ⟨s hy,least y hy⟩⟩⟩

theorem hubs_restrict (G : SimpleGraph V) (r : V → ℕ) (x : V) (s : U ⊆ W) :
    hubs G U r x ⊆ hubs G W r x := by
  intro y hy
  obtain ⟨u,p⟩ := hubs_mem.mp hy
  exact hubs_mem.mpr ⟨s u, p.mono (fun v hv => Finset.mem_filter.mpr
    ⟨s (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩)⟩

end Hierarchy
