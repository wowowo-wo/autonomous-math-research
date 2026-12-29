import PlanarHull.Plane
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Uniform coverings of grid balls by sets of small relative diameter -/

namespace PlanarHull

/-- A finite coloring, defined on the entire line, controls distances
between points of the interval [0,2] with the same color. -/
theorem real_cells (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∃ c : ℝ → Fin K, ∀ x y : ℝ,
      0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 2 → c x = c y → |x-y| ≤ ε := by
  refine ⟨⌊2 / ε⌋₊ + 1, fun t => ⟨⌊min t 2 / ε⌋₊,
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (min_le_right _ _) he.le))⟩,
    ?_⟩
  intro x y hx tx hy ty same
  have eq : ⌊x / ε⌋₊ = ⌊y / ε⌋₊ := by
    simpa only [min_eq_left tx,min_eq_left ty] using congrArg Fin.val same
  have a := Nat.floor_le (div_nonneg hx he.le)
  have b := Nat.lt_floor_add_one (x/ε)
  rw [eq] at a b
  have bound : |x/ε - y/ε| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [a,b,Nat.floor_le (div_nonneg hy he.le),
      Nat.lt_floor_add_one (y/ε)]
  rwa [← sub_div,abs_div,abs_of_pos he,div_le_iff₀ he,one_mul] at bound

theorem dist_le_twice (w : ℤ → ℕ) (p q : Pt) :
    dist w p q ≤ 2 * (man p q : ℝ) := by
  have up (x y z : ℤ) (h : y ≤ z) :
      steps w (x,y) (x,z) ≤ 2*(y-z).natAbs := by
    have vert := vertical (w := w) (x := x) h (fun t => 2*t)
      (by intro t _ _; unfold toll; split <;> omega)
    omega
  obtain ⟨x,y⟩ := p
  obtain ⟨z,t⟩ := q
  have hor := (horizontal w x z y).upper
  have path := steps_triangle w (x,y) (z,y) (z,t)
  have bound : steps w (x,y) (z,t) ≤ 2*man (x,y) (z,t) := by
    dsimp [man]
    rcases le_total y t with h|h
    · have := up z y t h
      omega
    have := up z t y h
    rw [steps_comm w (z,t) (z,y)] at this
    omega
  unfold dist
  exact_mod_cast bound

private theorem coords_man (x y : Pt) :
    (man x y : ℝ) = |(x.1 : ℝ)-y.1| + |(x.2 : ℝ)-y.2| := by
  have cast (z : ℤ) : (z.natAbs : ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [man,Nat.cast_add,cast,cast,Int.cast_sub,Int.cast_sub]

/-- The number of colors is independent of the center and radius. -/
theorem cells (w : ℤ → ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ (p : Pt) (n : ℕ), 0 < n → ∃ color : Pt → Fin K, ∀ x y : Pt,
      dist w x p ≤ n → dist w y p ≤ n → color x = color y → dist w x y ≤ ε * n := by
  obtain ⟨K,c,hc⟩ := real_cells (ε/4) (by linarith)
  refine ⟨K*K, ?_⟩
  intro p n hn
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let u (x a : ℤ) := 1 + ((x:ℝ) - a)/n
  have unit (x a : ℤ) (h : |(x:ℝ)-a| ≤ n) : 0 ≤ u x a ∧ u x a ≤ 2 := by
    have bound : |((x:ℝ)-a)/n| ≤ 1 := by
      rwa [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
    rw [abs_le] at bound
    unfold u
    constructor <;> linarith
  have coord (x y a : ℤ) (h : |(x:ℝ)-a| ≤ n) (k : |(y:ℝ)-a| ≤ n)
      (eq : c (u x a) = c (u y a)) : |(x:ℝ)-y| ≤ ε/4*n := by
    have d := hc _ _ (unit x a h).1 (unit x a h).2 (unit y a k).1 (unit y a k).2 eq
    unfold u at d
    rwa [add_sub_add_left_eq_sub,← sub_div,sub_sub_sub_cancel_right,abs_div,
      abs_of_pos pos,div_le_iff₀ pos] at d
  refine ⟨fun x => finProdFinEquiv (c (u x.1 p.1), c (u x.2 p.2)),?_⟩
  intro x y hx hy same
  have close (z : Pt) (h : dist w z p ≤ n) :
      |(z.1:ℝ) - p.1| ≤ n ∧ |(z.2:ℝ) - p.2| ≤ n := by
    have d := (dist_ge w z p).trans h
    rw [coords_man] at d
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans d,
      (le_add_of_nonneg_left (abs_nonneg _)).trans d⟩
  have eq := finProdFinEquiv.injective same
  have a := coord _ _ _ (close x hx).1 (close y hy).1 (congrArg Prod.fst eq)
  have b := coord _ _ _ (close x hx).2 (close y hy).2 (congrArg Prod.snd eq)
  apply (dist_le_twice w x y).trans
  rw [coords_man]
  linarith only [a,b]

end PlanarHull
