import CompletionSets.InfiniteArcs
import CompletionSets.Necessity

/-! # Positive weights must be bounded away from zero

For additive positive weights tending to zero we produce two sharp
boxes with endpoint error at most one. One metric in the first box
has no correction of finite weighted error in the second.
-/

namespace CompletionSets
noncomputable section

variable {X : Type*} {w : Table X}

/-- A failure of uniform separation forces unbounded weighted error.
The witnesses use only upper bounds on the distances. -/
theorem infinite_error (nn : ∀ x y, 0 ≤ w x y) (pos : ∀ x y, x ≠ y → 0 < w x y)
    (star : Star w) (fail : ¬ UniformAway w) :
    ∃ V U d : Table X, Sharp (fun _ _ => 0) V ∧ Sharp (fun _ _ => 0) U ∧
      Within w V U ∧ Fits (fun _ _ => 0) V d ∧
      ∀ K : ℝ, 0 ≤ K → ¬ ∃ q, Fits (fun _ _ => 0) U q ∧
        Within (fun x y => K*w x y) d q := by
  obtain ⟨c,hc,eq⟩ := star
  obtain ⟨d,md,val⟩ := Obstruction.star_metric hc pos eq
  obtain ⟨U,mU,x,y,ne,tiny⟩ := Obstruction.arcs hc pos eq fail
  let V : Table X := fun i j => max (U i j) (d i j)
  have err : Within w V U := by
    intro i j
    have le : d i j ≤ w i j := by
      by_cases ij : i = j
      · rw [ij,md.diag]
        exact nn j j
      exact (val i j ij).le
    exact ⟨max_le (le_add_of_nonneg_right (nn i j))
      (le.trans (le_add_of_nonneg_left (mU.nn i j))),
      (le_max_left _ _).trans (le_add_of_nonneg_right (nn i j))⟩
  refine ⟨V,U,d,Obstruction.zero_box (Obstruction.max_strict mU md),
    Obstruction.zero_box mU,err,⟨md,fun i j => ⟨md.nn _ _,le_max_right _ _⟩⟩,?_⟩
  rintro K hK ⟨q,hq,bound⟩
  have coeff : 0 < K+2 := by linarith only [hK]
  obtain ⟨a,b,ab,short,small⟩ := tiny _ (div_pos (hq.1.pos ne) coeff)
  have step : q a b ≤ w a b + K*w a b := by
    have up := (bound a b).2
    rwa [val a b ab] at up
  have lower : w a b * (K+2) < q x y := (lt_div_iff₀ coeff).mp small
  linarith only [short,step,lower,hq.1.tri x a y,hq.1.tri a b y,(hq.2 x a).2,(hq.2 b y).2]

theorem uniform_of_endpoint (nn : ∀ x y, 0 ≤ w x y) (sym : ∀ x y, w x y = w y x)
    (pos : ∀ x y, x ≠ y → 0 < w x y) (test : EndpointTest w) : UniformAway w := by
  by_contra fail
  obtain ⟨V,U,d,hV,hU,close,hd,impossible⟩ :=
    infinite_error nn pos (star_of_endpoint nn sym test) fail
  have low : Within w (fun _ _ => 0) (fun _ _ => 0) :=
    fun i j => by simpa using nn i j
  obtain ⟨q,hq,b⟩ := test _ _ _ _ hV hU low close d hd
  exact impossible 1 zero_le_one ⟨q,hq,by simpa only [one_mul] using b⟩

end
end CompletionSets
