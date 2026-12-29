import SumRank.Threshold

/-! # Finiteness of the optimal error and realization of arbitrary values -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ} {a b : ℝ}

theorem finite_sum_iff [Nonempty X] [Nonempty Y] (zd : ∀ x, d x x = 0) (ze : ∀ y, e y y = 0) :
    (errors (sumDist d e)).Nonempty ↔ (errors d).Nonempty ∧ (errors e).Nonempty := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i⟩ := ‹Nonempty X›
    obtain ⟨j⟩ := ‹Nonempty Y›
    exact ⟨⟨t,pull_errors (f := fun x => (x,j)) (fun _ _ => by simp [sumDist,ze]) h⟩,
      ⟨t,pull_errors (f := fun y => (i,y)) (fun _ _ => by simp [sumDist,zd]) h⟩⟩
  rintro ⟨⟨u,p⟩,⟨v,q⟩⟩
  exact ⟨_,swaps_subset _ (swap_product (approximate p (lt_add_one u)) (approximate q (lt_add_one v)))⟩

theorem sum_inf [Nonempty X] [Nonempty Y]
    (p : (errors d).Nonempty) (q : (errors e).Nonempty) :
    sInf (errors (sumDist d e)) = sInf (errors d) + sInf (errors e) := by
  have u := additive (isGLB_csInf p ⟨0,fun _ h => h.1⟩) (isGLB_csInf q ⟨0,fun _ h => h.1⟩)
  obtain ⟨a,z⟩ := p
  obtain ⟨b,w⟩ := q
  exact u.csInf_eq ⟨_,swaps_subset _ (swap_product
    (approximate z (lt_add_one a)) (approximate w (lt_add_one b)))⟩

theorem line_errors (sd : ∀ x y, d x y = d y x) :
    errors d = {B : ℝ | 0 ≤ B ∧ ∃ n ≥ 2, JL (sumDist d lineDist) n B} := by
  ext B
  constructor
  · rintro ⟨nb,n,hn,h⟩
    exact ⟨nb,n,hn,h.line⟩
  rintro ⟨nb,n,hn,h⟩
  exact ⟨nb,n,hn,(line_iff nb sd).mp h⟩

end
end SumRank
