import Exactness.Trim
import Exactness.Median

namespace Exactness
open Classical Finset
noncomputable section

variable {X : Type} [MetricSpace X]

theorem Exact.simplicial (h : Exact X) (R ε : ℝ) (hr : 0 < R) (he : 0 < ε) :
    ∃ (S : ℝ) (q : X → Row X), 0 ≤ S ∧ (∀ x, (q x).Finite) ∧
      (∀ x y, S < dist x y → (q x).weight y = 0) ∧
      ∀ x y, dist x y ≤ R → Close (q x) (q y) ε := by
  obtain ⟨S,hs,p,s,b⟩ := h R (ε/2) hr (by linarith)
  choose q fq sq a c using fun x => (p x).trim x (show 0 < ε/4 by linarith)
  refine ⟨S,q,hs,fq,fun x y hy => sq x y ?_ (s x y hy),?_⟩
  · rintro rfl
    simpa using (not_lt_of_ge hs) (by simpa using hy)
  intro x y hy J
  linarith [c x J,b x y hy J,a y J]

end
end Exactness
