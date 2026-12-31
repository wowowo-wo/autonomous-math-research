import Exactness.Global
import Exactness.Threshold

namespace Exactness
namespace Threshold

theorem sharp :
    Tests X 1 1 0 ∧ Kernel X 1 2 0 ∧
      ∀ S ε : ℝ, S < 2 → ε < 1/2 → ¬ Kernel X 1 S ε := by
  have h : Tests X 1 1 0 := local_rows
  refine ⟨h,by simpa using global_kernel h,?_⟩
  rintro S ε hs he ⟨p,s,b⟩
  exact obstruction S ε hs he p s b

end Threshold
end Exactness
