import CompletionSets.Implications

/-! # The test without assuming the infimum attained -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

open Necessity

theorem approximate_weights {w : Table X} (nn : ∀ x y, 0 ≤ w x y)
    (sym : ∀ x y, w x y = w y x) (pos : ∀ x y, x ≠ y → 0 < w x y) :
    ApproxTest w ↔ Star w ∧ UniformAway w := by
  refine ⟨fun h => ⟨star_of_approx nn sym h,?_⟩,fun g => weaken nn ((weights nn sym pos).mpr g)⟩
  by_contra bad
  obtain ⟨V,U,d,hV,hU,near,hd,impossible⟩ :=
    infinite_error nn pos (star_of_approx nn sym h) bad
  have low : Within w (fun _ _ => 0) (fun _ _ => 0) :=
    fun i j => by simpa using nn i j
  exact impossible 2 (by norm_num) (h _ _ _ _ hV hU low near 2 (by norm_num) d hd)

theorem scaled_test {w : Table X} (nn : ∀ x y, 0 ≤ w x y)
    (s : Star w) (sep : UniformAway w) {r : ℝ} (hr : 0 < r)
    {L U L' U' : Table X} (A : Sharp L U) (B : Sharp L' U') :
    Transfer (fun x y => r * w x y) L U L' U' ↔
      Directed (fun x y => r * w x y) L U L' U' := by
  obtain ⟨c,h,eq⟩ := s
  obtain ⟨a,pos,lower⟩ := sep
  refine ⟨transferred A, transfer_star B (fun _ => mul_nonneg hr.le (nn _ _)) ?_ ?_⟩
  · exact ⟨fun x => r*c x,fun x => mul_nonneg hr.le (h x),fun x y ne => by simp only [eq x y ne,mul_add]⟩
  exact .inr ⟨r*a,mul_pos hr pos,fun x y ne => mul_le_mul_of_nonneg_left (lower x y ne) hr.le⟩


end
end CompletionSets
