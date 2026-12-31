import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace Split

theorem compact_endpoints {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (h : ∀ (n : ℕ) (z : Fin n → X) (ε : ℝ), 0 < ε →
      ∃ x y, ∀ i, dist (z i) x + dist (z i) y < dist x y + ε) :
    ∃ x y : X, ∀ z, dist z x + dist z y = dist x y := by
  classical
  by_contra! hn
  let I := X × {r : ℝ // 0 < r}
  let U := fun i : I => {p : X × X |
    dist p.1 p.2 + i.2.val < dist i.1 p.1 + dist i.1 p.2}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt ((continuous_fst.dist continuous_snd).add continuous_const)
      ((continuous_const.dist continuous_fst).add (continuous_const.dist continuous_snd))
  have hc : Set.univ ⊆ ⋃ i, U i := by
    rintro ⟨x,y⟩ _
    obtain ⟨z, hz⟩ := hn x y
    have hl := dist_triangle x z y
    rw [dist_comm x z] at hl
    have hp := lt_of_le_of_ne hl (Ne.symm hz)
    refine Set.mem_iUnion.mpr ⟨(z, ⟨(dist z x + dist z y - dist x y)/2, by linarith⟩), ?_⟩
    change dist x y + (dist z x + dist z y - dist x y)/2 < dist z x + dist z y
    linarith
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (a,a)))
  obtain ⟨j, _, hj⟩ := s.exists_min_image (fun k => k.2.val) ⟨i,hi⟩
  let e := (Fintype.equivFin s).symm
  obtain ⟨x,y,hxy⟩ := h _ (fun l => (e l).val.1) j.2.val j.2.property
  obtain ⟨k,hk,hu⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (x,y)))
  obtain ⟨l,hl⟩ := e.surjective ⟨k,hk⟩
  specialize hxy l
  rw [hl] at hxy
  exact (not_lt_of_ge (add_le_add_right (hj k hk) (dist x y))) (lt_trans hu hxy)

end Split
