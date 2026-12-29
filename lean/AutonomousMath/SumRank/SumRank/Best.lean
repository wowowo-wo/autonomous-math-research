import SumRank.Swap
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max

/-! # A best competitor to the diagonal -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {n : ℕ} {A : Fin n → Fin n → ℝ} {B : ℝ}

theorem best (A : Fin n → Fin n → ℝ) (p : Perm (Fin n)) (hp : p ≠ 1) :
    ∃ q : Perm (Fin n), q ≠ 1 ∧ score A p ≤ score A q ∧
    ∀ t : Perm (Fin n), t ≠ 1 → score A t ≤ score A q := by
  classical
  let s := (univ : Finset (Perm (Fin n))).erase 1
  have m : p ∈ s := mem_erase.mpr ⟨hp,mem_univ _⟩
  obtain ⟨q,hm,hs⟩ := exists_max_image s (score A) ⟨p,m⟩
  exact ⟨q,(mem_erase.mp hm).1,hs _ m,fun t ht => hs t (mem_erase.mpr ⟨ht,mem_univ _⟩)⟩

theorem descent (p : Perm (Fin n)) (h : p ≠ 1) : ∃ i, p i < i := by
  by_contra! up
  have hh : ∀ i, (i : Fin n).val ≤ (p i).val := fun i => up i
  apply h
  ext i
  exact Finset.sum_eq_sum_iff_of_le (s := univ) (f := fun x : Fin n => x.val)
    (g := fun x => (p x).val) (fun k _ => hh k) |>.mp
    (Equiv.sum_comp p (fun x => x.val)).symm i (mem_univ _) |>.symm

theorem inversion (p : Perm (Fin n)) (h : p ≠ 1) : ∃ i j, i < j ∧ p j < p i := by
  by_contra! good
  have s : StrictMono p := fun i j lt =>
    lt_of_le_of_ne (good i j lt) (p.injective.ne lt.ne)
  obtain ⟨i,hi⟩ := descent p h
  exact (not_lt_of_ge (s.id_le i)) hi

theorem monge (nn : 0 ≤ B)
    (pos : ∀ i j k l, i < j → k < l → B < A i k + A j l - A i l - A j k) : Gap A B := by
  intro p hp
  change B < score A 1 - score A p
  obtain ⟨q,hq,hpq,maxq⟩ := best A p hp
  obtain ⟨i,j,lt,lt'⟩ := inversion q hq
  have ex := exchange A q lt.ne
  have h := pos _ _ _ _ lt lt'
  by_cases e : q * swap i j = 1
  · rw [e] at ex
    linarith
  have := maxq _ e
  linarith

end
end SumRank
