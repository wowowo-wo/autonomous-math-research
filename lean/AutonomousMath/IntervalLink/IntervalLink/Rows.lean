import IntervalLink.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/- Adapted from the ComponentCosts package of preprint 020 by Ryo Fukano. -/

namespace IntervalLink.Linear
variable {X I : Type} (R : I → Set X) (K : Type) [Field K] {Z L : Type}
  [AddCommGroup Z] [Module K Z]

/-- One vector per relation. Equal range sets give identical activation
conditions, even if they have different indices. -/
def generated (j : L → I) (s : L → ℝ) (v : L → Z) (i : I) (t : ℝ) : Submodule K Z :=
  ⨆ l, ⨆ (_ : R (j l) ⊆ R i ∧ s l ≤ t), Submodule.span K ({v l} : Set Z)

theorem generator_mem (j : L → I) (s : L → ℝ) (v : L → Z) (l : L)
    (i : I) (t : ℝ) (h : R (j l) ⊆ R i ∧ s l ≤ t) :
    v l ∈ generated R K j s v i t :=
  (le_iSup₂_of_le l h le_rfl :
    Submodule.span K ({v l} : Set Z) ≤ generated R K j s v i t)
    (Submodule.subset_span (Set.mem_singleton _))

theorem generated_le (j : L → I) (s : L → ℝ) (v : L → Z)
    (i : I) (t : ℝ) (P : Submodule K Z)
    (h : ∀ l, R (j l) ⊆ R i ∧ s l ≤ t → v l ∈ P) :
    generated R K j s v i t ≤ P :=
  iSup_le fun l => iSup_le fun hl => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (h l hl))


end IntervalLink.Linear
