import Light.SlitWalk

namespace Light.Slit
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {ρ L : ℝ} {n i : ℕ}
variable (D : Inserted ρ L X)

/-- A map respecting costs on the exterior and projecting the diamond to
an arclength segment is contractive for the whole intrinsic metric. -/
theorem Inserted.collapse (f : X → Y) (e : ℝ → Y)
    (old : ∀ x y v, D.exterior x y v → dist (f x) (f y) ≤ v)
    (segment : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (e s) (e t) ≤ |t-s|)
    (bank : ∀ p, inside ρ L p → f (D.ι p) = e p.1) :
    LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  by_contra! less
  obtain ⟨u,hu,path⟩ := D.approx _ _ _ less
  suffices dist (f x) (f y) ≤ u by exact (hu.not_ge this)
  clear hu less
  induction path with
  | nil => simp
  | @outside b c s t _ _ _ h ih =>
    exact (dist_triangle _ _ _).trans (add_le_add ih (old b c t h))
  | @chord p q s _ hp hq ih =>
    refine (dist_triangle _ _ _).trans (add_le_add ih ?_)
    rw [bank p hp, bank q hq]
    exact (segment p.1 ⟨hp.1,hp.2.1⟩ q.1 ⟨hq.1,hq.2.1⟩).trans (le_max_left _ _)

theorem tip_left (hl : 0 < L) : inside ρ L (0,0) := by
  simp [inside,hl.le]

theorem tip_right (hl : 0 < L) : inside ρ L (L,0) := by
  simp [inside,hl.le]

theorem Inserted.halves (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n) (hi : i ≤ n) :
    dist (D.ι (0,0)) (D.ι (mark ρ L n i)) ≤ L/2 ∧
      dist (D.ι (mark ρ L n i)) (D.ι (L,0)) ≤ L/2 := by
  have h := mark_inside hp hl hn hi
  have hw := mark_width hp hl hn hi
  have hw' : |(mark ρ L n i).2| ≤ ρ * (L/2) := hw.trans (by nlinarith)
  have eq : (mark ρ L n i).1 = L/2 := rfl
  constructor
  · refine (D.chord _ _ (tip_left hl) h).trans ?_
    simp only [sub_zero,eq]
    rw [gauge_horiz hp (by rwa [abs_of_pos (half_pos hl)]),abs_of_pos (half_pos hl)]
  · refine (D.chord _ _ h (tip_right hl)).trans ?_
    simp only [zero_sub,eq, show L-L/2 = L/2 by ring]
    rw [gauge_horiz hp (by rwa [abs_of_pos (half_pos hl),abs_neg]),abs_of_pos (half_pos hl)]

/-- Equality of the two leg lengths requires only that the ends have
not been shortened. In particular it follows by collapsing to an old
minimizing segment of length L. -/
theorem Inserted.midpoint (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n) (hi : i ≤ n)
    (endpoints : L ≤ dist (D.ι (0,0)) (D.ι (L,0))) :
    dist (D.ι (0,0)) (D.ι (mark ρ L n i)) = L/2 ∧
      dist (D.ι (mark ρ L n i)) (D.ι (L,0)) = L/2 := by
  obtain ⟨a,b⟩ := D.halves hp hl hn hi
  have e := endpoints.trans (dist_triangle _ (D.ι (mark ρ L n i)) _)
  constructor <;> linarith

end Light.Slit
