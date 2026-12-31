import Rips.ContiguousAction

namespace Rips.Lower
open Ordered Finset

/-- A simplicial retraction up to contiguity gives a homology isomorphism.
Only the inclusion is used as the forward map, so the inverse choices need
not commute with changing scales. -/
theorem retract_bijective (K : Type) [Field K] (q : ℕ) {X : Type} [Fintype X] [LinearOrder X]
    {A H : Finset (Finset X)} {p : X → X} (h : Retracts A H p) :
    Function.Bijective (pushH K q (tuples_mono h.sub)) := by
  have back : ∀ s ∈ H, s.image p ∈ A := by
    have m := h.back
    rw [Subsingleton.elim (show DecidableEq X from fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq X)] at m
    exact m
  constructor
  · intro x y eq
    obtain ⟨u,rfl⟩ := (chainBoundaries K q (tuples A)).mkQ_surjective x
    obtain ⟨v,rfl⟩ := (chainBoundaries K q (tuples A)).mkQ_surjective y
    have hz : (u-v).val ∈ spanB K q H :=
      (Submodule.Quotient.eq (chainBoundaries K q (tuples H))).mp
        (show Submodule.Quotient.mk (pushCycles K q (tuples_mono h.sub) u) =
          Submodule.Quotient.mk (pushCycles K q (tuples_mono h.sub) v) from eq)
    have hp : action K q p (u-v).val ∈ spanB K q A := action_boundary p h.small back hz
    have z := (spanB K q A).sub_mem hp (chain_difference h.small h.chain (u-v))
    rw [sub_sub_cancel] at z
    exact (Submodule.Quotient.eq (chainBoundaries K q (tuples A))).mpr z
  · intro y
    obtain ⟨z,rfl⟩ := (chainBoundaries K q (tuples H)).mkQ_surjective y
    let w := transport p h.small back z
    refine ⟨(chainBoundaries K q (tuples A)).mkQ w,?_⟩
    apply (Submodule.Quotient.eq (chainBoundaries K q (tuples H))
      (x := pushCycles K q (tuples_mono h.sub) w) (y := z)).mpr
    exact chain_difference h.large (.single h.step) z

end Rips.Lower
