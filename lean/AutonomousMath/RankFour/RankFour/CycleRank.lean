import RankFour.CycleAssembly
import RankFour.CycleExtraction

/-! The sharp threshold in each block size. -/

namespace RankFour.CycleGraph.Data

open Module

variable {I T : Type} (g : Data I T) [Finite I] [Finite T]
  {K : Type} [Field K] {d r : ℕ}

/-- Independent sets of the side-information graph split off direct sums. -/
theorem independent_bound {J : Type} [Fintype J] (a : J → g.Vertex)
    (hc : ∀ {i j}, i ≠ j → a j ∈ g.adj (a i))
    (fit : BlockFit K g.adj d r) : Fintype.card J * d ≤ r := by
  classical
  obtain ⟨W,h⟩ := blockFit_iff.mp fit
  obtain ⟨P,rangeP,idem,off⟩ := Magic.projections h
  let U := fun i => W (a i)
  let e := LinearMap.lsum K (fun i => ↥(U i)) K (fun i => (U i).subtype)
  have read (i : J) (v : ∀ j, U j) : P (a i) (e v) = (v i).val := by
    simp only [e, LinearMap.lsum_apply, LinearMap.sum_apply]
    change P (a i) (∑ j, (v j).val) = _
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨a,ha⟩ := (show (v i).val ∈ LinearMap.range (P (a i)) by
        rw [rangeP]; exact (v i).property)
      rw [← ha]
      exact LinearMap.congr_fun (idem _) a
    · intro j _ hj
      obtain ⟨a,ha⟩ := (show (v j).val ∈ LinearMap.range (P (a j)) by
        rw [rangeP]; exact (v j).property)
      rw [← ha]
      exact LinearMap.congr_fun (off _ _ (hc hj.symm)) a
    · simp
  have inj : Function.Injective e := by
    intro x y hxy
    funext i
    exact Subtype.ext (by rw [← read i x, hxy, read])
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype] at le
  simpa [U, h.1] using le

theorem lower_bound (fit : BlockFit K g.adj d r) : 4 * d ≤ r := by
  simpa [Slot] using g.independent_bound g.axis g.axis_adj fit

/-- This is exactly the independence number as soon as the dimension-nine
witness for two-dimensional messages is available. -/
theorem independence_four (fit : BlockFit K g.adj 2 9) :
    IsGreatest {n : ℕ | ∃ a : Fin n → g.Vertex, ∀ i j, i ≠ j → a j ∈ g.adj (a i)} 4 := by
  refine ⟨⟨g.axis, fun _ _ => g.axis_adj⟩, ?_⟩
  rintro n ⟨a, ha⟩
  have h := g.independent_bound a (fun {i j} => ha i j) fit
  rw [Fintype.card_fin] at h
  omega

/-- The largest defect suffices, since the test vertices are pairwise nonadjacent. -/
theorem fit_with_spare (two : (2 : K) ≠ 0) (v : I → (End K (Fin d → K))ˣ)
    (m : ℕ) (hv : ∀ t, (g.product v t)^2 = 1 ∧
      finrank K (LinearMap.range ((g.product v t).val - 1)) ≤ m) :
    BlockFit K g.adj d (4*d + m) := by
  have cyc (t : T) : FourCycle.Fits (g.factor v t 0) (g.factor v t 1)
      (g.factor v t 2) (g.factor v t 3) (Fin m → K) := by
    apply FourCycle.fits_of_involution _ _ _ _ two
    · have sq := (hv t).1
      rw [pow_two] at sq
      exact congrArg Units.val sq
    · rw [finrank_pi, Fintype.card_fin]
      exact (hv t).2
  choose R L diag out back using fun t => g.witness (Fin m → K) v t (cyc t)
  have f := g.assemble two v Xaxis Yaxis R L axes diag out back
  simpa [Ambient, finrank_prod, finrank_pi_fintype, Slot] using f

theorem at_four (two : (2 : K) ≠ 0) :
    BlockFit K g.adj d (4*d) ↔
    ∃ v : I → (End K (Fin d → K))ˣ, ∀ t, g.product v t = 1 := by
  constructor
  · intro fit
    obtain ⟨W,h⟩ := blockFit_iff.mp fit
    exact g.extract (S := W) (Fin d → K) two (by simp) (by simpa using h)
  · rintro ⟨v,hv⟩
    exact g.fit_with_spare two v 0 (by intro t; simp [hv])

end RankFour.CycleGraph.Data
