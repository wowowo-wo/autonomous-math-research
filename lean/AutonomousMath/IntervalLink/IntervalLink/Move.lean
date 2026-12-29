import IntervalLink.Cost

namespace IntervalLink.Word
variable {L d M : ℕ} {x y : Word L d M} {a : Fin (2*d) → ℕ}
def unitStep (l : Fin L) (s : Fin (2*d)) : Coeff L d :=
  fun i j => if i = l then (if j = s then 1 else 0) else 0

def Move (a : Fin (2*d) → ℕ) (x y : Word L d M) : Prop :=
  ∃ (l : Fin L) (s : Fin (2*d)), Diff a x y (unitStep l s)

end IntervalLink.Word
