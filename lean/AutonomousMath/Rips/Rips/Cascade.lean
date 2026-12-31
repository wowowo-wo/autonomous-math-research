import Rips.Layers
namespace Rips
open Finset Classical
noncomputable section

variable {X J : Type} [Fintype X] [MetricSpace X] {m L Q : ℕ} {r : Fin m → ℝ}

theorem cascade (pos : ∀ i, 0 < r i) (grow : ∀ i j, i < j → 2*r i ≤ r j)
    (hl : 1 ≤ L) (hm : m^2 ≤ L) (hq : 1 ≤ Q) (hn : 4*Fintype.card X ≤ 2^Q)
    (S : Finset (Fin m))
    (g : X → X) (T : Finset J) (U : J → Finset X) (x : J → X) (i t : J → Fin m)
    (valid : ∀ j ∈ T, i j ≤ t j ∧ t j ∈ S)
    (balls : ∀ j ∈ T, ∀ y ∈ U j, dist y (x j) ≤ 2*r (i j)) :
    ∃ f : Fin m → X → X, Layers Q r S g f ∧
      (∑ j ∈ T, (8:ℝ) ^ ((U j).image (f (t j))).card) ≤
        ∑ j ∈ T, (env 8 (remCost L r S (i j) (t j))) ^ ((U j).image g).card := by
  induction S using Finset.strongInductionOn generalizing g T with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let a := S.max' hs
      have ha := S.max'_mem hs
      have mx (j) (hj : j ∈ S) : j ≤ a := le_max' S j hj
      obtain ⟨p,hp,step⟩ := stage pos grow hl hm hq hn S a ha mx g T U x i t valid balls
      obtain ⟨f,hf,h⟩ := ih (S.erase a) (erase_ssubset ha) p (T.filter fun j => t j ≠ a)
        (fun j hj => ⟨(valid j (mem_filter.mp hj).1).1,mem_erase.mpr
          ⟨(mem_filter.mp hj).2,(valid j (mem_filter.mp hj).1).2⟩⟩)
        (fun j hj => balls j (mem_filter.mp hj).1)
      refine ⟨_, hf.push mx hp, le_trans ?_ step⟩
      rw [← sum_filter_add_sum_filter_not T (fun j => t j ≠ a),
        ← sum_filter_add_sum_filter_not T (fun j => t j ≠ a)
          (fun j => env 8 (remCost L r (S.erase a) (i j) (t j)) ^ ((U j).image p).card)]
      apply add_le_add
      · exact le_trans (le_of_eq (sum_congr rfl fun j hj => by
          rw [ite_eq_right (mem_filter.mp hj).2])) h
      apply le_of_eq
      refine sum_congr rfl fun j hj => ?_
      have et : t j = a := not_not.mp (mem_filter.mp hj).2
      rw [ite_eq_left et,et,rem_last L r S _ a mx]
    have ht : T = ∅ := eq_empty_of_forall_notMem fun j hj => hs ⟨_,(valid j hj).2⟩
    refine ⟨fun _ => id,?_,by simp [ht]⟩
    constructor <;> simp [not_nonempty_iff_eq_empty.mp hs]

end
end Rips
