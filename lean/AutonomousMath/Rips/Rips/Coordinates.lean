import Rips.Homology
import Mathlib.Data.Fintype.Vector

namespace Rips.Lower
open Classical Finset
noncomputable section

variable {X K : Type} [Field K] [Fintype X] {q : ℕ} {S : List X → Prop}

def simplices (q : ℕ) (S : List X → Prop) : Finset (List X) :=
  (univ.image (fun l : List.Vector X (q+1) => l.val)).filter S

theorem mem_simplices (l : List X) : l ∈ simplices q S ↔ l.length = q+1 ∧ S l := by
  rw [simplices,mem_filter]
  constructor
  · rintro ⟨hl,hs⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hl
    exact ⟨v.property,hs⟩
  · rintro ⟨hl,hs⟩
    exact ⟨mem_image.mpr ⟨⟨l,hl⟩,mem_univ _,rfl⟩,hs⟩

/-- The supported functionals used for homology have the usual finite
coordinates on ordered simplices, obtained by testing indicator cochains. -/
theorem chain_coordinates (z : chainCycles K q S) (f : List X → K) :
    z.val f = ∑ l ∈ simplices q S, f l * z.val (Pi.single l 1) := by
  let L : (List X → K) →ₗ[K] K :=
    { toFun := z.val
      map_add' := z.property.1
      map_smul' := z.property.2.1 }
  let g : List X → K := ∑ l ∈ simplices q S, f l • Pi.single l 1
  have eq : L (f-g) = 0 := by
    apply z.property.2.2.1
    intro l hl hs
    rw [Pi.sub_apply,sub_eq_zero]
    unfold g
    rw [Finset.sum_apply,sum_eq_single_of_mem l ((mem_simplices _).mpr ⟨hl,hs⟩)]
    · simp
    intro m _ h
    simp [Pi.single_eq_of_ne h.symm]
  rw [map_sub,sub_eq_zero] at eq
  change L f = _
  rw [eq]
  unfold g
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

end
end Rips.Lower
