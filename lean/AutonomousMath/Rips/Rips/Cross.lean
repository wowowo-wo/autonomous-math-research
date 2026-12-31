import Rips.Cup
import Rips.OrderedPrism

namespace Rips.Lower
open Classical
noncomputable section
variable {X Y K I J : Type} [Field K] [MetricSpace X] [MetricSpace Y] [LinearOrder Y] {q : ℕ} {r : ℝ}

def prismMap (Q : Pairing Y K J q r) (j : J) :
    (List (X × Y) → K) →ₗ[K] (X → X → K) where
  toFun f x y := Q.test j (prism x y f)
  map_add' f g := by
    funext x y
    change Q.test j (prism x y (f+g)) = Q.test j (prism x y f) + Q.test j (prism x y g)
    rw [← map_add]
    exact congrArg (Q.test j) (funext (prism_add x y f g))
  map_smul' c f := by
    funext x y
    change Q.test j (prism x y (c • f)) = c • Q.test j (prism x y f)
    rw [← map_smul]
    exact congrArg (Q.test j) (funext (prism_smul x y c f))

omit [MetricSpace X] in
theorem test_delta (Q : Pairing Y K J q r) (j : J) (f : List (X × Y) → K) (x y : X) :
    Q.test j (prism x y (delta f)) =
    Q.test j (fun l => f (l.map (Prod.mk y))) - Q.test j (fun l => f (l.map (Prod.mk x))) := by
  rw [← add_zero (Q.test j (prism x y (delta f))),← Q.kills j (prism x y f),← map_add,← map_sub]
  exact congrArg (Q.test j) (funext (prism_delta x y f))

omit [MetricSpace X] in
theorem test_cup (Q : Pairing Y K J q r) (j : J) (p : X → X → K) (h : ∀ x, p x x = 0)
    (f : List Y → K) (x y : X) :
    Q.test j (prism x y (cup p f)) = p x y * Q.test j f := by
  rw [← smul_eq_mul,← map_smul,← sub_eq_zero,← map_sub]
  apply Q.support
  intro l hl _ _
  exact sub_eq_zero.mpr (prism_cup x y p h f l (by rintro rfl; simp at hl))

variable [LinearOrder X]
local instance (priority := 2000) : LinearOrder (X × Y) := lexOrder X Y

def cross (P : Periods X K I r) (Q : Pairing Y K J q r) (hr : 1 ≤ r) :
    Pairing (X × Y) K (I × J) (q+1) r where
  co i := cup (P.p i.1) (Q.co i.2)
  closed i := cup_closed P Q i.1 i.2
  test i := (P.oriented i.1).comp (prismMap Q i.2)
  support i f h := by
    apply P.ordered_support
    intro a b hab hablt
    apply Q.support
    intro l hl hs ho
    exact ordered_prism_zero a b f l hab hablt hs ho fun t ht => h t (by omega)
  kills i f := by
    change P.oriented i.1 (fun a b => Q.test i.2 (prism a b (delta f))) = 0
    simp only [test_delta]
    exact P.ordered_kills i.1 (fun a => Q.test i.2 (fun l => f (l.map (Prod.mk a))))
  dual i j := by
    change P.oriented i.1 (fun a b => Q.test i.2 (prism a b (cup (P.p j.1) (Q.co j.2)))) = _
    simp only [test_cup Q i.2 _ (P.diag j.1),Q.dual]
    by_cases h : i.2 = j.2
    · simp [h,P.ordered_dual hr,Prod.ext_iff]
    · simp [h,Prod.ext_iff]
      exact map_zero (P.oriented i.1)

end
end Rips.Lower
