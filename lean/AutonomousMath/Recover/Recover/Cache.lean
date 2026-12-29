import Recover.Game

/-! # Skipping measurements whose answers are already forced -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}

theorem Plan.cache {b : Bill X} (h : Plan P S b) :
    Plan P S (fun d => min (unknown S:ℝ) (b d)) := by
  induction h with
  | empty h => exact .empty h
  | done h nn => exact .done h (fun d hd => le_min (by positivity) (nn d hd))
  | @query S b x y _ ih =>
    by_cases t : Known S x y
    · by_cases ne : S.Nonempty
      case neg => exact .empty ne
      obtain ⟨d,hd⟩ := ne
      have e : ask S x y d = S := Set.Subset.antisymm ask_sub (fun a ha => ⟨ha,t a ha d hd⟩)
      have r := ih d hd
      rw [e] at r
      exact r.mono fun a _ => min_le_min le_rfl (sub_le_self _ zero_le_one)
    refine .query x y (fun d hd => (ih d hd).mono ?_)
    intro e _
    have lt := unknown_lt (ask_sub (d := d)) t known_ask
    have le : (unknown (ask S x y d):ℝ) + 1 ≤ unknown S := by exact_mod_cast lt
    rw [le_sub_iff_add_le]
    exact le_min (le_trans (add_le_add_left (min_le_left _ _) _) le)
      ((le_sub_iff_add_le).mp (min_le_right _ _))
  | coin p pos le _ _ avg l r =>
    refine .coin p pos le l r ?_
    intro d hd
    refine le_min ?_ ?_
    · apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) pos)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr le)))
      exact le_of_eq (by ring)
    exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) pos)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr le))).trans (avg d hd)
  | @uniform S b I s ne a _ avg ih =>
    refine .uniform s ne (fun i d => min (unknown S:ℝ) (a i d)) ih ?_
    intro d hd
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ((sum_le_sum fun i _ => min_le_right _ _).trans (avg d hd))
    exact (sum_le_sum (fun i _ => min_le_left (unknown S:ℝ) (a i d))).trans (by simp)
  | mono _ le ih => exact ih.mono (fun d hd => min_le_min le_rfl (le d hd))

theorem Plan.all_pairs {b : Bill X} (h : Plan P S b) :
    Plan P S (fun d => min ((Fintype.card X:ℝ)^2) (b d)) := by
  apply h.cache.mono
  intro d _
  apply min_le_min _ le_rfl
  have t : unknown S ≤ Fintype.card X ^ 2 := by
    unfold unknown
    exact (card_filter_le ..).trans (by simp [pow_two])
  exact_mod_cast t

end
end Recover
