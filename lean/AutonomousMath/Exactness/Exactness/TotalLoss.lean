import Exactness.Sharp

namespace Exactness.Threshold
open Finset

theorem total_loss :
    Tests X 1 1 0 ∧ Kernel X 1 2 0 ∧
      ∀ S ε : ℝ, S < 2 → ε < 1 → ¬ Kernel X 1 S ε := by
  refine ⟨sharp.1,sharp.2.1,?_⟩
  rintro S ε hs he ⟨p,supp,close⟩
  let δ := (1-ε)/2
  have pos : 0 < δ := by unfold δ; linarith
  have grow (N : ℕ) : ∃ (J : Finset X) (k : ℕ), ∀ t : ℕ, k ≤ t →
      N*δ ≤ ∑ y ∈ J, (p ⟨true,t⟩).weight y := by
    induction N with
    | zero => exact ⟨∅,0,fun _ _ => by simp⟩
    | succ N ih =>
      obtain ⟨J,k,prev⟩ := ih
      let n := max k (J.sup X.idx + 1)
      let v : X := ⟨false,n⟩
      have zero (y : X) (hy : y ∈ J) : (p v).weight y = 0 := by
        have small : y.idx < n := (Nat.lt_succ_of_le (le_sup hy)).trans_le (le_max_right _ _)
        have ne : v ≠ y := fun e => small.ne (congrArg X.idx e.symm)
        have off : ¬link v y := by simp [link,v,small.not_ge]
        apply supp
        change S < cost v y
        rwa [cost,ite_eq_right ne,ite_eq_right off]
      have lim : Filter.Tendsto (fun K : Finset X => ∑ y ∈ K, (p v).weight y)
          Filter.atTop (nhds 1) := (p v).total
      obtain ⟨K,hK⟩ := (lim.eventually (lt_mem_nhds (show ε+δ < 1 by
        unfold δ; linarith))).exists
      change ε+δ < ∑ y ∈ K, (p v).weight y at hK
      have eq : ∑ y ∈ K \ J, (p v).weight y = ∑ y ∈ K, (p v).weight y := by
        apply sum_subset sdiff_subset
        intro y hy h
        exact zero y (by_contra fun hn => h (mem_sdiff.mpr ⟨hy,hn⟩))
      refine ⟨J ∪ (K \ J),n,?_⟩
      intro t ht
      let u : X := ⟨true,t⟩
      have b := close v u ((near v u).mpr (Or.inr (Or.inr ⟨rfl,Or.inr ht⟩))) (K \ J)
      rw [sum_union (disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hz).2 hy), Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (prev t ((le_max_left _ _).trans ht)) (by linarith only [b,eq,hK])
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  obtain ⟨J,k,large⟩ := grow N
  have small := (p ⟨true,k⟩).charge.le_one J
  rw [Row.finite_mass] at small
  exact ((div_lt_iff₀ pos).mp hN).not_ge ((large k le_rfl).trans small)

end Exactness.Threshold
