import Rips.RetractHomology
import Rips.Dimensions
import Rips.Transfer
import Rips.InterleavingBound

namespace Rips.Lower
noncomputable section
variable {X : Type} [Fintype X] [LinearOrder X]

def orderedTheory (K : Type) [Field K] (q : ℕ) : FaceTheory X K where
  obj A := Homology K q (tuples A)
  inc h := pushH K q (tuples_mono h)
  refl A := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (chainBoundaries K q (tuples A)).mkQ_surjective x
    rfl
  trans a b x := LinearMap.congr_fun (pushH_comp K q (tuples_mono a) (tuples_mono b)) x
  iso := fun h => retract_bijective K q h

theorem simultaneous (X : Type) [Fintype X] [MetricSpace X] [Nonempty X] [LinearOrder X] :
    ∃ A H S, ∃ h : Approximation X A H S (factor (Fintype.card X)),
      ∀ (K : Type) [Field K] (q : ℕ),
        (persistent K q h.inc).Bounded (104 * Fintype.card X) ∧
        Nonempty (Interleaving (persistent K q h.inc) (persistent K q (vr_mono X))
          (factor (Fintype.card X))) ∧
        Nonempty (Interleaving (persistent K q h.inc) (persistent K q (intrinsic_mono X))
          (factor (Fintype.card X))) := by
  obtain ⟨A,H,S,h⟩ := approximation X
  refine ⟨A,H,S,h,?_⟩
  intro K _ q
  let D : FaceTheory X K := orderedTheory K q
  exact ⟨small_bounded K q h, D.transfer h (vr_mono X) h.rips, D.transfer h (intrinsic_mono X) h.cech⟩

end
end Rips.Lower
