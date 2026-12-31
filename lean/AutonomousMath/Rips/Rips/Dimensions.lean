import Rips.Coordinates
import Rips.Persistence

namespace Rips.Lower

open Classical
noncomputable section

variable {X : Type} [LinearOrder X] [Fintype X]

theorem simplex_bound (q : ℕ) (A : Finset (Finset X)) :
    Fintype.card ↥(simplices q (tuples A)) ≤ A.card := by
  let f : ↥(simplices q (tuples A)) → ↥A := fun l => ⟨l.val.toFinset, by
    obtain ⟨hl,_,he|he⟩ := (mem_simplices _).mp l.property
    · simp [he] at hl
    · exact he⟩
  have hf : Function.Injective f := by
    intro l r eq
    have e : l.val.toFinset = r.val.toFinset := congrArg Subtype.val eq
    obtain ⟨_,lo,_⟩ := (mem_simplices _).mp l.property
    obtain ⟨_,ro,_⟩ := (mem_simplices _).mp r.property
    apply Subtype.ext
    exact lo.eq_of_mem_iff ro (fun x => by rw [← List.mem_toFinset,e,List.mem_toFinset])
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem homology_dimension (K : Type) [Field K] (q : ℕ) (A : Finset (Finset X)) :
    Module.Finite K (Homology K q (tuples A)) ∧
    Module.finrank K (Homology K q (tuples A)) ≤ A.card := by
  let f : chainCycles K q (tuples A) →ₗ[K] (↥(simplices q (tuples A)) → K) :=
    { toFun := fun z l => z.val (Pi.single l.val 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro z w he
    apply Subtype.ext
    funext g
    rw [chain_coordinates z g, chain_coordinates w g]
    refine Finset.sum_congr rfl ?_
    intro l hl
    have eq := congrFun he ⟨l,hl⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at eq
    convert congrArg (g l * ·) eq using 3 <;> ext x <;> simp [Pi.single_apply]
  have : Module.Finite K (chainCycles K q (tuples A)) := Module.Finite.of_injective f hf
  refine ⟨inferInstance, (Submodule.finrank_quotient_le _).trans ?_⟩
  refine (LinearMap.finrank_le_finrank_of_injective hf).trans ?_
  rw [Module.finrank_pi]
  exact simplex_bound q A

theorem small_bounded [MetricSpace X] (K : Type) [Field K] (q : ℕ)
    {A H : ℝ → Finset (Finset X)} {S : Finset (Finset X)} {c : ℝ}
    (h : Approximation X A H S c) : (persistent K q h.inc).Bounded (104*Fintype.card X) := by
  intro t _
  obtain ⟨fin, dim⟩ := homology_dimension K q (A t)
  exact ⟨fin, dim.trans ((Finset.card_le_card (h.total t)).trans h.bound)⟩

end
end Rips.Lower
