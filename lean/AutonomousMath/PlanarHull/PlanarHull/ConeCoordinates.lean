import PlanarHull.ConeError

/-! # Coordinate limits and rounding around a moving basepoint -/

namespace PlanarHull
namespace Coordinates
noncomputable section
open Filter Topology

variable {ω : ℕ → ℝ} {w : ℤ → ℕ} {D : ConeData Pt}

def axis (D : ConeData Pt) (p : ℕ → Pt) (j : Pt → ℤ) (n : ℕ) : ℝ :=
  ((j (p n) : ℝ) - j (D.base n)) / D.scale n

structure Located (D : ConeData Pt) (p : ℕ → Pt) (x y : ℝ) : Prop where
  fst : Tendsto (axis D p Prod.fst) (D.ultra : Filter ℕ) (𝓝 x)
  snd : Tendsto (axis D p Prod.snd) (D.ultra : Filter ℕ) (𝓝 y)

private theorem man_real (p q : Pt) :
    (man p q : ℝ) = |(p.1 : ℝ) - q.1| + |(p.2 : ℝ) - q.2| := by
  have h (a : ℤ) : (a.natAbs : ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [man,Nat.cast_add,h,h,Int.cast_sub,Int.cast_sub]

private theorem man_axis (D : ConeData Pt) (p q : ℕ → Pt) (n : ℕ) :
    (man (p n) (q n) : ℝ) / D.scale n =
      |axis D p Prod.fst n - axis D q Prod.fst n| +
      |axis D p Prod.snd n - axis D q Prod.snd n| := by
  simp only [man_real,axis,← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_pos (D.pos n),add_div]

theorem Located.limit {p q : ℕ → Pt} {x y u v : ℝ}
    (hp : Located D p x y) (hq : Located D q u v)
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0))
    (upper : ∀ p q : Pt, dist w p q ≤ (man p q : ℝ) + 1 + ω (man p q)) :
    Tendsto (fun n => dist w (p n) (q n) / D.scale n) (D.ultra : Filter ℕ)
      (𝓝 (|x-u| + |y-v|)) := by
  apply rescaled_distance sub upper
  exact ((hp.fst.sub hq.fst).abs.add (hp.snd.sub hq.snd).abs).congr
    (fun n => (man_axis D p q n).symm)

theorem origin (D : ConeData Pt) : Located D D.base 0 0 := by
  constructor <;> exact (tendsto_const_nhds (x := (0:ℝ))).congr fun n => by simp [axis]

abbrev Point (w : ℤ → ℕ) (D : ConeData Pt) := Representative (gridMetric w) D

def coord (p : Point w D) (j : Pt → ℤ) : ℝ :=
  limUnder (D.ultra : Filter ℕ) (axis D p.seq j)

theorem located (p : Point w D) :
    Located D p.seq (coord p Prod.fst) (coord p Prod.snd) := by
  obtain ⟨K,h⟩ := p.bound
  have pair : ∀ᶠ n in (D.ultra : Filter ℕ),
      |axis D p.seq Prod.fst n| + |axis D p.seq Prod.snd n| ≤ K := by
    filter_upwards [h] with n hn
    have bound := (div_le_div_of_nonneg_right (dist_ge w (p.seq n) (D.base n))
      (D.pos n).le).trans hn
    simpa only [man_real,axis,abs_div,abs_of_pos (D.pos n),add_div] using bound
  constructor
  · exact ultra_limit (pair.mono fun _ hk => (le_add_of_nonneg_right (abs_nonneg _)).trans hk)
  · exact ultra_limit (pair.mono fun _ hk => (le_add_of_nonneg_left (abs_nonneg _)).trans hk)

private theorem round_limit (D : ConeData Pt) (a : ℝ) :
    Tendsto (fun n => (⌊D.scale n * a⌋ : ℝ) / D.scale n)
      (D.ultra : Filter ℕ) (𝓝 a) := by
  have t := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (D.grows.mono_left D.free)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ t
  filter_upwards with n
  rw [Real.dist_eq, div_sub' (D.pos n).ne', abs_div, abs_of_pos (D.pos n)]
  refine div_le_div_of_nonneg_right ?_ (D.pos n).le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (D.scale n * a), Int.lt_floor_add_one (D.scale n * a)]

/-- Round both coordinates after scaling, and translate by the basepoint. -/
theorem realize
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0))
    (upper : ∀ p q : Pt, dist w p q ≤ (man p q : ℝ) + 1 + ω (man p q))
    (D : ConeData Pt) (x y : ℝ) : ∃ p : Point w D, Located D p.seq x y := by
  let p (n : ℕ) := ((D.base n).1 + ⌊D.scale n*x⌋, (D.base n).2 + ⌊D.scale n*y⌋)
  have hp : Located D p x y := by
    constructor
    · exact (round_limit D x).congr fun n => by simp [axis,p]
    · exact (round_limit D y).congr fun n => by simp [axis,p]
  have limit := hp.limit (origin D) sub upper
  exact ⟨⟨p, _,limit.eventually_le_const (lt_add_one _)⟩,hp⟩

end
end Coordinates
end PlanarHull
