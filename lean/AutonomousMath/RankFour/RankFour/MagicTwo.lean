import RankFour.CycleGraph
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Quantitative extension of the characteristic-two obstruction of David Ganz, Hexagon 2612.09426v1,
Proposition 11.1. We compare negative events across intersecting
cliques and group the resulting errors by their six context deficits. -/

namespace RankFour
namespace Magic

variable {R : Type} [Ring R] {p q : Outcome → R}

private def event (p : Outcome → R) (b : Outcome → Bool) : R :=
  ∑ i, if b i then p i else 0

private theorem agree
    {b c : Outcome → Bool} (hc : Consistent p q b c) :
    event p b * (∑ j, q j) = (∑ i, p i) * event q c := by
  unfold event
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : b i = c j
  · rw [h]
    cases c j <;> simp
  · specialize hc i j h
    cases b i <;> cases c j <;> simp [hc]

private theorem even (two : ∀ a : R, a + a = 0) (p : Outcome → R) :
    event p parity = event p fst + event p snd := by
  unfold event
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨_|_, _|_⟩ _ <;> simp [parity, fst, snd, two]

private def total (p : Outcome → R) := ∑ i, p i

private theorem defect (two : ∀ a : R, a + a = 0)
    {b c : Outcome → Bool} (hc : Consistent p q b c) :
    event p b * (1 - total q) + (1 - total p) * event q c = event p b + event q c := by
  rw [mul_sub, sub_mul, one_mul, mul_one, ← add_sub_add_comm, total, total, agree hc,
    two, sub_zero]

open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {d : ℕ}

private noncomputable def rk (a : End K V) := finrank K (LinearMap.range a)

private theorem rk_add (a b : End K V) : rk (a+b) ≤ rk a + rk b :=
  (Submodule.finrank_mono (LinearMap.range_add_le a b)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem budget (p : Outcome → End K V)
    (rank : ∀ i, rk (p i) = d)
    (mul : ∀ i j, p i * p j = if i = j then p i else 0) :
    4*d ≤ rk (total p) ∧ rk (1 - total p) + 4*d ≤ finrank K V := by
  let C (i : Outcome) := (LinearMap.range (p i)).subtype
  let L := LinearMap.lsum K (fun i => ↥(LinearMap.range (p i))) K C
  have read (t : ∀ i, LinearMap.range (p i)) (i : Outcome) : p i (L t) = (t i).val := by
    change p i (∑ j, (t j).val) = _
    rw [map_sum, Finset.sum_eq_single i]
    · obtain ⟨a,ha⟩ := (t i).property
      rw [← ha]
      exact LinearMap.congr_fun (by simpa using mul i i : p i * p i = p i) a
    · intro j _ hj
      obtain ⟨a,ha⟩ := (t j).property
      rw [← ha]
      exact LinearMap.congr_fun (by simpa [Ne.symm hj] using mul i j : p i * p j = 0) a
    · simp
  have inj : Function.Injective L := by
    intro t s h
    funext i
    exact Subtype.ext (by rw [← read t i, h, read])
  have dim : finrank K (LinearMap.range L) = 4*d := by
    unfold rk at rank
    rw [LinearMap.finrank_range_of_inj inj, finrank_pi_fintype]
    simp [rank, Outcome]
  have fix (t : ∀ i, LinearMap.range (p i)) : total p (L t) = L t := by
    unfold total
    rw [LinearMap.sum_apply]
    simp only [read]
    rfl
  rw [← dim]
  constructor
  · apply Submodule.finrank_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨_,fix t⟩
  · apply le_trans _ (LinearMap.finrank_range_add_finrank_ker (1 - total p)).le
    apply Nat.add_le_add_left
    apply Submodule.finrank_mono
    rintro _ ⟨t,rfl⟩
    simp [fix]

private theorem parity_sum (two : ∀ a : R, a + a = 0) (p : Outcome → R) (c : Context) :
    ∑ i, event p (label c i) = if c = (true,2) then total p else 0 := by
  rw [Fin.sum_univ_three]
  have both : event p parity + event p oddParity = total p := by
    unfold event total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold oddParity
    cases parity i <;> simp
  by_cases e : c = (true,2)
  · simpa [label, e, even two] using both
  · simp [label, e, even two, two]

private theorem sum_bound (A : Fin 3 → End K V) (h : ∀ i, rk (A i) + 4*d ≤ finrank K V) :
    rk (∑ i, A i) + 12*d ≤ 3 * finrank K V := by
  rw [Fin.sum_univ_three]
  have := rk_add (A 0 + A 1) (A 2)
  have := rk_add (A 0) (A 1)
  have := h 0
  have := h 1
  have := h 2
  omega

theorem lower_two (two : (2 : K) = 0) {S : Vertex → Submodule K V}
    (fit : Fits (Single neighbors) d S) : 14*d ≤ 3 * finrank K V := by
  obtain ⟨P, ranges, idem, kill⟩ := projections fit
  let p (c : Context) (i : Outcome) := P (c,i)
  have cap (c : Context) : 4*d ≤ rk (total (p c)) ∧
      rk (1 - total (p c)) + 4*d ≤ finrank K V := by
    apply budget
    · intro i
      unfold rk p
      rw [ranges, fit.1]
    · intro i j
      split
      · next e => subst j; exact idem _
      · next n => exact kill _ _ (Or.inl ⟨rfl,n⟩)
  have dbl (a : End K V) : a + a = 0 := by rw [← two_smul K, two, zero_smul]
  let X (i j : Fin 3) := event (p (false,i)) (label (false,i) j)
  let Y (i j : Fin 3) := event (p (true,j)) (label (true,j) i)
  let A (j : Fin 3) := (∑ i, X i j) * (1 - total (p (true,j)))
  let B (i : Fin 3) := (1 - total (p (false,i))) * (∑ j, Y i j)
  have hA : rk (∑ j, A j) + 12*d ≤ 3 * finrank K V := by
    apply sum_bound
    intro j
    apply le_trans _ (cap (true,j)).2
    apply Nat.add_le_add_right
    unfold rk A
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hB : rk (∑ i, B i) + 12*d ≤ 3 * finrank K V := by
    apply sum_bound
    intro i
    apply le_trans _ (cap (false,i)).2
    exact Nat.add_le_add_right (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) _
  have h : (∑ j, A j) + (∑ i, B i) = total (p (true,2)) := by
    unfold A B
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    have cross (i j : Fin 3) :
        X i j * (1 - total (p (true,j))) + (1 - total (p (false,i))) * Y i j =
        X i j + Y i j := by
      apply defect dbl
      intro a b n
      exact kill _ _ (Or.inr ⟨Bool.false_ne_true,n⟩)
    simp only [← Finset.sum_add_distrib, cross]
    simp only [Finset.sum_add_distrib]
    conv => lhs; rhs; rw [Finset.sum_comm]
    simp [X, Y, parity_sum dbl]
  have high := rk_add (∑ j, A j) (∑ i, B i)
  rw [h] at high
  have low := (cap (true,2)).1
  omega

end Magic

namespace CycleGraph.Data

variable {I T K : Type}

theorem lower_of_two (g : Data I T) [Finite I] [Finite T] [Nonempty I] [Field K]
    (two : (2 : K) = 0) {d n : ℕ} (fit : BlockFit K g.adj d n) : 14*d ≤ 3*n := by
  obtain ⟨S,h⟩ := blockFit_iff.mp fit
  obtain ⟨j⟩ := ‹Nonempty I›
  simpa using Magic.lower_two two (g.cell_fits h j)

theorem not_four_of_two (g : Data I T) [Finite I] [Finite T] [Nonempty I] [Field K]
    (two : (2 : K) = 0) (d : ℕ) [NeZero d] : ¬ BlockFit K g.adj d (4*d) := by
  intro h
  have bound := g.lower_of_two two h
  have := NeZero.pos d
  omega

end CycleGraph.Data
end RankFour
