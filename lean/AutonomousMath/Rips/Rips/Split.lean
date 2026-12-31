import Rips.Local
import Rips.Family

namespace Rips
open Finset Classical
noncomputable section
variable {X J : Type} [Fintype X] [MetricSpace X]

theorem split (L Q : ℕ) (hl : 1 ≤ L) (hq : 1 ≤ Q) (hn : 4*Fintype.card X ≤ 2^Q)
    (R : ℝ) (hR : 0 < R) (g : X → X)
    (T : Finset J) (U : J → Finset X) (x : J → X) (r e : J → ℝ)
    (hball : ∀ j ∈ T, ∀ y ∈ U j, dist y (x j) ≤ 2*r j)
    (hr : ∀ j ∈ T, 0 < r j ∧ r j ≤ R)
    (he : ∀ j ∈ T, 0 ≤ e j)
    (small : ∀ j ∈ T, 2*8*(e j+prob L R (r j)) ≤ 1) :
    ∃ f : X → X, (∀ y, g (f y) = g y ∧ dist y (f y) ≤ 4096*Q*R) ∧
      (∑ j ∈ T, (env 8 (e j)) ^ ((U j).image f).card) ≤
        ∑ j ∈ T, (env 8 (e j+prob L R (r j))) ^ ((U j).image g).card := by
  let z j := env 8 (e j)
  let b j := env 8 (e j+prob L R (r j))
  have pp (j) (hj : j ∈ T) := prob_nn L R (r j) hl hR (hr j hj).1
  have hz (j) (hj : j ∈ T) : 1 ≤ z j := env_one (by norm_num)
    (by linarith only [pp j hj,small j hj])
  have hb (j) (hj : j ∈ T) : 1 ≤ b j := env_one (by norm_num) (small j hj)
  suffices hc : ∀ P : Finset X, P.Nonempty → ∀ a : J → ℝ, (∀ j ∈ T, 0 ≤ a j) →
      ∃ f : X → X, (∀ y ∈ P, f y ∈ P ∧ dist y (f y) ≤ 4096*Q*R) ∧
        (∑ j ∈ T, a j*z j ^ ((U j ∩ P).image f).card) ≤
          ∑ j ∈ T, a j*b j ^ (if (U j ∩ P).Nonempty then (1:ℕ) else 0) by
    simpa only [one_mul] using family T U (fun _ => 1) z b (by intros;norm_num)
      hz hb g _ hc
  intro P hP a ha
  have ne : Nonempty P := hP.to_subtype
  have hp : 4*P.card ≤ 2^Q := (Nat.mul_le_mul_left 4 (card_le_univ P)).trans hn
  obtain ⟨w,hw,hw'⟩ := select_weighted T (box P (4096*L*Q)) (weight (4096*L))
    (fun _ _ => weight_nonneg _ _) (box_pos P _ _ (by omega) hq)
    a (fun j => b j ^ (if (U j ∩ P).Nonempty then (1:ℕ) else 0)) ha
    (fun j w => z j ^ ((U j ∩ P).image (assign P L R w)).card)
    (fun j hj => local_bound P L Q R (r j) hl hq hp (hr j hj).1 (hr j hj).2
      (x j) (U j) (hball j hj) _ _ (hz j hj)
      (env_small (by norm_num) (he j hj) (pp j hj) (small j hj))
      (transform_env (by norm_num) (he j hj) (pp j hj) (small j hj)))
  exact ⟨_,assign_dist P L R w hl hR Q hw,hw'⟩

end
end Rips
