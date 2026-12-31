import ProductBarycenters.SumMain
import ProductBarycenters.Examples

namespace Split

variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}
    {b : Law (X × Y) → X × Y}

/-- A law carried by at most two points, allowing the points to coincide. -/
def Two (μ : Law X) :=
  ∃ x y : X, ∀ f g : X → ℝ, f x = g x → f y = g y → μ.avg f = μ.avg g

theorem Two.bound {μ : Law X} (h : Two μ) (hd : Space d) (z : X) (r : ℝ)
    (hr : ∀ x, r + d z x ≤ μ.avg (fun u => d u x)) : r ≤ 0 := by
  obtain ⟨x,y,hs⟩ := h
  exact tight_two hd μ x y z r hs (hr x) (hr y)

/-- Replacing the second marginal by any point preserves the first output. -/
theorem first_two (hd : Space d) (he : Space e) (sd : Separated d) (se : Separated e)
    (hb : CouplingBar (addDist d e) b) (μ : Law (X × Y))
    (hx : Two (μ.push Prod.fst)) (hy : Two (μ.push Prod.snd)) (a : Y) :
    (b μ).1 = (b ((μ.push Prod.fst).push fun x => (x,a))).1 := by
  let ν := μ.push Prod.fst
  let row := fun y : Y => ν.push fun x => (x,y)
  have fixed (y : Y) : (b (row y)).2 = y := by
    apply se
    refine le_antisymm (hx.bound hd (b (row y)).1 _ ?_) (he.nn _ _)
    intro x
    have h := hb.doss (row y) (x,y)
    rw [add_comm]
    simpa only [addDist, row, ν, Law.push, he.self, add_zero] using h
  have same (y : Y) : b (row y) = ((b (row a)).1,y) := by
    refine Prod.ext (sd _ _ (le_antisymm ?_ (hd.nn _ _))) (fixed y)
    have h := hb.1 (row y) (row a) (ν.push fun x => ((x,y),(x,a))) ⟨rfl,rfl⟩
    change d (b (row y)).1 (b (row a)).1 + e (b (row y)).2 (b (row a)).2 ≤
      ν.avg (fun x => d x x + e y a) at h
    simp only [fixed, hd.self, zero_add, Law.const] at h
    linarith
  apply sd
  refine le_antisymm (hy.bound he (b μ).2 _ ?_) (hd.nn _ _)
  intro y
  have h := hb.1 μ (row y) (μ.push fun u => (u,(u.1,y))) ⟨μ.push_id,rfl⟩
  rw [same] at h
  simpa only [addDist, Law.push, hd.self, zero_add, row, ν] using h

theorem first_two_eq (hd : Space d) (he : Space e) (sd : Separated d) (se : Separated e)
    (hb : CouplingBar (addDist d e) b) (μ ν : Law (X × Y))
    (hx : Two (μ.push Prod.fst)) (hy : Two (μ.push Prod.snd))
    (hy' : Two (ν.push Prod.snd)) (h : μ.push Prod.fst = ν.push Prod.fst) :
    (b μ).1 = (b ν).1 := by
  have hx' : Two (ν.push Prod.fst) := h ▸ hx
  rw [first_two hd he sd se hb μ hx hy (b μ).2,
    first_two hd he sd se hb ν hx' hy' (b μ).2, h]

end Split
