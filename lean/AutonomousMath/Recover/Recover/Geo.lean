import Recover.GeoState

/-! # Selecting an interrupted sweep

The graph of known entries used by the tests need not be connected.
Bounds are comparisons with all metrics extending its edge lengths.
-/

namespace Recover

namespace Geo

variable {X : Type} [Fintype X]

/-- If some bound fails, select the first failure in the two ordered lists. -/
theorem first_failure (R : X → X → Prop) (A : Table X) :
    (∀ x y, Upper R A x y ∧ Lower R A x y) ∨ ∃ x y, Failed R A x y := by
  classical
  let badUp := Finset.univ.filter (fun p : X × X => ¬ Upper R A p.1 p.2)
  by_cases nu : badUp.Nonempty
  · obtain ⟨⟨x,y⟩, mem, least⟩ := badUp.exists_min_image (fun p => A p.1 p.2) nu
    refine Or.inr ⟨x, y, Or.inl ⟨(Finset.mem_filter.mp mem).2, ?_⟩⟩
    intro u v lt
    by_contra fails
    exact lt.not_ge (least (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fails⟩))
  have upper (x y : X) : Upper R A x y := by
    by_contra fails
    exact nu ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fails⟩⟩
  let badLo := Finset.univ.filter (fun p : X × X => ¬ Lower R A p.1 p.2)
  by_cases nl : badLo.Nonempty
  · obtain ⟨⟨x,y⟩, mem, greatest⟩ := badLo.exists_max_image (fun p => A p.1 p.2) nl
    refine Or.inr ⟨x, y, Or.inr ⟨(Finset.mem_filter.mp mem).2, upper, ?_⟩⟩
    intro u v lt
    by_contra fails
    exact lt.not_ge (greatest (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fails⟩))
  left
  intro x y
  refine ⟨upper x y, ?_⟩
  by_contra fails
  exact nl ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fails⟩⟩

end Geo

open Geo

/-- Either the transcript already determines the table, or the first failure
gives a new pair to query or a list of exactly `D` known neighbors. -/
theorem sweep {X : Type} [Fintype X] {D : ℕ} {S : Set (Table X)} {A : Table X}
    (hm : AllMetric S) (ha : Ready S A) (hD : 1 ≤ D) : Sweep S A D := by
  obtain ⟨N, st, full⟩ := Geo.maximal S A hD
  rcases first_failure (Network S N) A with complete | ⟨x, y, bad⟩
  · left
    have determined (d : Table X) (hd : d ∈ S) : d = A := by
      funext u v
      obtain ⟨up, lo⟩ := complete u v
      have ag := st.respects hm ha hd
      exact le_antisymm (up d (hm d hd) ag) (lo d (hm d hd) ag)
    intro d hd e he
    exact (determined d hd).trans (determined e he).symm
  right
  refine ⟨N, st.bound, ?_⟩
  have pay := st.charge hm ha bad
  by_cases known : Known S x y
  · right
    have fx : ¬ Full S x := fun f => bad.absent (Or.inl f)
    have fy : ¬ Full S y := fun f => bad.absent (Or.inr (Or.inl f))
    by_cases listed : x ∈ N y
    · have miss : y ∉ N x := fun h => bad.absent (Or.inr (Or.inr ⟨listed, h⟩))
      have pay' := st.charge hm ha (bad.swap ha.symm)
      exact ⟨x, fx, full y x miss (knownSwap hm known) fy pay', st.stored x⟩
    · exact ⟨y, fy, full x y listed known fx pay, st.stored y⟩
  exact Or.inl ⟨x, y, known, pay⟩

end Recover
