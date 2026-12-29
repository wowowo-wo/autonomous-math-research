import Multicoloring.KneserRealize

/-! Exact minima on the product itself, before interpolation. -/

namespace Multicoloring.Kneser

open Wiring

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {r : ℕ} {b : I → ℕ}

/-- Every product contains a clique of size r. -/
theorem product_lower (hr : 3 ≤ r) (hb : ∀ i, 0 < b i)
    {K : Type} [Field K] {d n : ℕ} (h : BlockFit K (conflict r b) d n) : r*d ≤ n := by
  let D := productDesign hr b hb
  obtain ⟨t,_⟩ := subset_extend hr b ∅ (by simp)
  obtain ⟨s,hs⟩ := D.realize t ∅ (by simp)
  obtain ⟨C,hc,pair,_⟩ := D.cover s t (Finset.disjoint_iff_inter_eq_empty.mpr hs)
  have edge : ∀ {i j : ↥C}, i ≠ j → j.val ∈ conflict r b i.val :=
    fun {i j} ne => pair i.property j.property (fun e => ne (Subtype.ext e))
  simpa only [Fintype.card_coe, hc] using
    Stretch.independent_bound (fun i : ↥C => i.val) edge h

/-- Three separate minimum tests, each equivalent to the generator condition.
The field and the scalar system can be chosen independently. -/
theorem product_minima (hr : 3 ≤ r) (hb : ∀ i, 0 < b i)
    (K : Type) [Field K] (L : Type) [RCLike L] (d : ℕ) :
    let U := conflict r b
    let M := AddSubmonoid.closure (Set.range b)
    (IsLeast {n | BlockFit K U d n} (r*d) ↔ d ∈ M) ∧
    (IsLeast {n | Ortho L U d n} (r*d) ↔ d ∈ M) ∧
    (IsLeast {n | Palette U d n} (r*d) ↔ d ∈ M) := by
  refine ⟨⟨fun h => (exact_iff hr hb K d).mp h.1, fun h =>
    ⟨(exact_iff hr hb K d).mpr h, fun _ f => product_lower hr hb f⟩⟩, ?_, ?_⟩
  · exact ⟨fun h => (exact_iff hr hb L d).mp (block_of_ortho h.1),
      fun h => ⟨(palette_of_mem h).ortho L,
        fun _ f => product_lower hr hb (block_of_ortho f)⟩⟩
  · exact ⟨fun h => (exact_iff hr hb K d).mp (Palette.block h.1 K),
      fun h => ⟨palette_of_mem h, fun _ f => product_lower hr hb (Palette.block f K)⟩⟩

end Multicoloring.Kneser
