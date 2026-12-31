import Rips.ChainAction

namespace Rips.Lower.Ordered
open Classical Finset
noncomputable section

/-- For complexes the ambient boundary span already consists of cycles.
Thus the intersection used in the quotient discards no boundaries. -/
theorem boundaries_are_cycles (K : Type) [Field K] (q : ℕ) {X : Type} [LinearOrder X]
    {A : Finset (Finset X)} (c : Complex A) : spanB K q A ≤ chainCycles K q (tuples A) := by
  apply Submodule.span_le.mpr
  rintro b ⟨l,hl,hs,rfl⟩
  refine ⟨fun f g => delta_add f g _,fun d f => delta_smul d f _,?_,fun _ f => delta_sq f _⟩
  intro f h
  refine (delta_congr l f 0 ?_).trans (congrFun (map_zero D) l)
  intro t ht ts
  exact h _ (by omega) (on_face c (tuple_face l hl hs) (by omega : t.length = q+1)
    (hs.1.sublist ts) (fun _ hx => List.mem_toFinset.mpr (ts.subset hx)))

end
end Rips.Lower.Ordered
