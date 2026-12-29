import Multicoloring.KneserRank
import Multicoloring.KneserProduct
import Multicoloring.KneserWeights
import Multicoloring.KneserProfile
import Multicoloring.StretchRank
import Mathlib.NumberTheory.FrobeniusNumber

/-! Exact integral profiles at every integer rate at least three. -/
namespace Multicoloring.Kneser

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {r : ℕ} {b : I → ℕ}

theorem exact_iff (hr : 3 ≤ r) (hb : ∀ i, 0 < b i) (K : Type) [Field K] (d : ℕ) :
    BlockFit K (conflict r b) d (r*d) ↔ d ∈ AddSubmonoid.closure (Set.range b) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (productDesign hr b hb).rank_weights (K := K) (d := d) h
    exact weights_mem hr hb w hw
  · exact fun h => (palette_of_mem h).block K

theorem common_profile (hr : 3 ≤ r) (hb : ∀ i, 0 < b i) (i : I) :
    Profile (Stretch.adj (conflict r b) r (b i)) r (AddSubmonoid.closure (Set.range b)) := by
  obtain ⟨t,_⟩ := subset_extend hr b ∅ (by simp)
  let : Nonempty (Vertex r b) := ⟨t⟩
  apply profile_of_bounds
  · intro K _ d n h
    rcases (Stretch.lower hr (hb i) h).eq_or_lt with e|lt
    · subst n
      exact Or.inr ⟨rfl,(exact_iff hr hb K d).mp (Stretch.contract hr (hb i) h)⟩
    · exact Or.inl lt
  · rintro d n (lt|⟨rfl,mem⟩)
    · exact (Stretch.extra hr (hb i) (palette_block r b i) d).mono lt
    · exact Stretch.liftPalette _ le_rfl (palette_of_mem mem)

theorem positive_generators (M : AddSubmonoid ℕ) (hM : M ≠ ⊥) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (b : ι → ℕ),
      (∀ i, 0 < b i) ∧ AddSubmonoid.closure (Set.range b) = M := by
  obtain ⟨s,eq,fs⟩ := M.fg_iff.mp (Nat.addSubmonoid_fg M)
  let t := {x | x ∈ s ∧ 0 < x}
  have ft : t.Finite := fs.subset fun _ h => h.1
  let b : t → ℕ := fun i => i.val
  have same : AddSubmonoid.closure (Set.range b) = M := by
    rw [← eq]
    apply le_antisymm
    · apply AddSubmonoid.closure_le.mpr
      rintro _ ⟨i,rfl⟩
      exact AddSubmonoid.subset_closure i.property.1
    · apply AddSubmonoid.closure_le.mpr
      intro x hx
      by_cases h : x = 0
      · subst x; exact zero_mem _
      exact AddSubmonoid.subset_closure ⟨⟨x,hx,Nat.pos_of_ne_zero h⟩,rfl⟩
  have nt : Nonempty t := by
    by_contra hn
    apply hM
    rw [← same]
    exact bot_unique (AddSubmonoid.closure_le.mpr fun x hx => by
      obtain ⟨i,_⟩ := hx
      exact (hn ⟨i⟩).elim)
  exact ⟨t,ft.fintype,nt,b,fun i => i.property.2,same⟩

/-- One finite undirected graph realizes the prescribed profile simultaneously
for all fields, for real and complex orthogonality, and for multicoloring. -/
theorem realize (hr : 3 ≤ r) (M : AddSubmonoid ℕ) (hM : M ≠ ⊥) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (U : ι → Set ι),
      (∀ {x y}, y ∈ U x → x ∈ U y) ∧ (∀ x, x ∉ U x) ∧
      (∀ x, (U x).Nonempty) ∧ Profile U r M := by
  classical
  obtain ⟨J,fj,⟨i⟩,d,hd,rfl⟩ := positive_generators M hM
  let : Nonempty J := ⟨i⟩
  obtain ⟨t,_⟩ := subset_extend hr d ∅ (by simp)
  let : Nonempty (Vertex r d) := ⟨t⟩
  have irr (x : Vertex r d) : x ∉ conflict r d x := by
    intro h
    have e : x.val = ∅ := disjoint_self.mp (show Disjoint x.val x.val from h)
    have hsize := x.property i
    rw [e,filter_empty,card_empty] at hsize
    exact (hd i).ne hsize
  refine ⟨Stretch.Vertex (Vertex r d) r (d i), inferInstance,
    ⟨(t,Sum.inl 0)⟩,Stretch.adj (conflict r d) r (d i),?_,Stretch.irrefl irr,
    Stretch.nonisolated hr (hd i),common_profile hr hd i⟩
  exact fun {_ _} h => Stretch.symm (U := conflict r d)
    (fun {_ _} h => Disjoint.symm h) h

end Multicoloring.Kneser
