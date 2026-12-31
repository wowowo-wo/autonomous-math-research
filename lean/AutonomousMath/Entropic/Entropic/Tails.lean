import Entropic.Cap

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

def tail (f : X × X → ℝ) (u : ℝ) :=
  ∑ x ∈ G.space, if u < f x then f x else 0

end
end Entropic.Regular
