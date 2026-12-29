import CompletionSets.PatternDistance
import CompletionSets.PatternUniform

/-! # Transfer on arbitrary label sets with a common allowance

A route with no transfer edge dominates the target realization.
Every other upper route costs at least the positive budget floor.
With a zero common allowance the original metric already works.
-/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical

variable {X : Type*} {P : Spec X} {A B : Data P} {d e : Table X} {r : ℝ}

namespace Distance

private theorem cap_price (hd : Strict d)
    (floor : ∀ x y, x ≠ y → ¬ P.H x y → r ≤ P.b x y)
    {x y : X} {n s : ℕ} {a u : ℝ} (w : Arc B d x y n a u s) (hn : n = 0)
    (hs : 0 < s) : r ≤ a := by
  cases w with
  | cap ne h => exact (floor _ _ ne h).trans (le_add_of_nonneg_left (hd.nn _ _))
  | _ => omega

theorem strict_floor (hd : Strict d) (g : Satisfies P B e) (hr : 0 < r)
    (floor : ∀ x y, x ≠ y → ¬ P.H x y → r ≤ P.b x y) : Strict (graph B d) := by
  have p := pseudo hd g
  refine ⟨p,?_⟩
  intro x y ne
  refine (lt_min (g.1.pos ne) hr).trans_le (lower ?_)
  intro k a u s w
  by_cases obs : s = 0
  · have dist : e x y ≤ a := w.fresh g (by decide) obs
    exact (min_le_left _ _).trans dist
  obtain ⟨i,j,l,b,t,m,v,q,n₁,n₂,c₂,u₂,c₁,u₁,z₁,z₂,edge,paid,left,right,
    _,count,cost,_,_⟩ := w.rotate (by omega)
  obtain rfl : n₁ = 0 := by omega
  obtain rfl : n₂ = 0 := by omega
  have start : 0 ≤ c₁ := (p.nn _ _).trans (upper hd g left)
  have stop : 0 ≤ c₂ := (p.nn _ _).trans (upper hd g right)
  have middle := cap_price hd floor edge (by omega) paid
  rw [cost]
  exact (min_le_right _ _).trans
    (middle.trans (le_add_of_nonneg_left (add_nonneg start stop)))

end Distance

theorem sufficient_floor (h : Criterion P) (hr : 0 < r)
    (floor : ∀ x y, x ≠ y → ¬ P.H x y → r ≤ P.b x y) : Works P := by
  intro A B d e c f g
  exact ⟨_,Distance.transfer h c f g (cycle_safe h c f g)
    (Distance.strict_floor f.1 g hr floor)⟩

theorem sufficient_uniform (h : Criterion P) (hr : 0 ≤ r) (b : Constant P r) : Works P := by
  rcases hr.eq_or_lt with zero|pos
  · intro A B d e c f g
    refine ⟨d,⟨f.1,?_⟩,fun x y =>
      ⟨le_add_of_nonneg_right (P.bn x y),le_add_of_nonneg_right (P.bn x y)⟩⟩
    intro x y ne obs
    have price : P.δ x y ≤ 0 := (h.edge x y ne obs).trans_eq ((b x y ne).trans zero.symm)
    obtain ⟨lo,up⟩ := f.2 x y ne obs
    obtain ⟨_,l,u,_⟩ := c x y ne obs
    constructor <;> linarith only [lo,up,l,u,price]
  exact sufficient_floor h pos (fun x y ne _ => (b x y ne).ge)

end
end CompletionSets.Pattern
