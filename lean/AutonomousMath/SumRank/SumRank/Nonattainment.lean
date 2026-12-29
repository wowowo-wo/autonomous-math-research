import SumRank.Endpoint

/-! # Realizing open and closed rays of admissible errors -/


namespace SumRank
noncomputable section
open Finset Equiv

namespace Bonus
variable {c : ℝ}

theorem open_ray (hc : 0 ≤ c) : errors (dist true c) = Set.Ioi c := by
  ext B
  refine ⟨fun hb => lt_of_not_ge (fun (h : B ≤ c) => obstruction true (c := c) (fun i =>
    lt_of_le_of_lt (by linarith : B/2 ≤ c/2) (show c/2 < bonus true c i by
      simp only [bonus,ite_true]
      exact lt_add_of_pos_right _ (by positivity))) hb),?_⟩
  intro h
  change c < B at h
  obtain ⟨K,cut⟩ := exists_nat_gt (1 / (B/2-c/2))
  refine tail_bound true hc (hc.trans h.le) (K := K) ?_
  intro i hi
  simp only [bonus,ite_true]
  have a := (div_lt_iff₀ (show 0 < B/2-c/2 by linarith)).mp cut
  have z : (K:ℝ) ≤ i + 1 := by
    have l : (K:ℝ) ≤ i := Nat.cast_le.mpr hi
    linarith
  have u := a.trans_le (mul_le_mul_of_nonneg_right z (show 0 ≤ B/2-c/2 by linarith))
  have aux : 1/((i:ℝ)+1) ≤ B/2-c/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem closed_ray (hc : 0 ≤ c) : errors (dist false c) = Set.Ici c := by
  ext B
  constructor
  · intro hb
    exact le_of_not_gt fun (h : B < c) => obstruction false (c := c)
      (fun i => by simp only [bonus,Bool.false_eq_true,ite_false]; linarith) hb
  intro h
  change c ≤ B at h
  refine tail_bound false hc (hc.trans h) (K := 0) ?_
  intro i _
  simp only [bonus,Bool.false_eq_true,ite_false]
  linarith

end Bonus

end
end SumRank
