import Light.RadialBase

namespace Light
variable {X : Type*} [MetricSpace X] {p q o : X} {r s D : ℝ}

def Sample (o p : X) (r s : ℝ) (i : ℕ) (z : X) : Prop :=
  ∃ j : ℕ, dist o p - 2*s - r ≤ dist o z ∧ dist o z ≤ dist o p - s - r ∧
    dist o z = dist o p - 2*s - r + 3*r*i - s*j ∧
    8*s*j - (2*s+3*r) ≤ dist p z ∧ dist p z ≤ 8*s*j + (2*s+3*r)

theorem sample_exists (g : Interpolates X) {E : Set ℝ}
    (hE : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ r) (h : Chain (dist o ⁻¹' E) r p q)
    (hr : 0 < r) (hs : 8*r ≤ s) (hD : 32*s ≤ D) (hq : D ≤ dist p q)
    {i : ℕ} (hi : 24*r*i ≤ D) :
    ∃ z : X, dist p z < 2*D ∧ Sample o p r s i z := by
  have sp : 0 < s := by linarith
  let j := ⌊3*r*i/s⌋₊
  have hj : s*j ≤ 3*r*i := by
    rw [mul_comm]
    exact (le_div_iff₀ sp).mp (Nat.floor_le (by positivity))
  have hj' : 3*r*i < s*j + s := by
    have hh := (div_lt_iff₀ sp).mp (Nat.lt_floor_add_one (3*r*i/s))
    dsimp [j]
    linarith
  obtain ⟨x,hx,hl,hu⟩ := h.cross hr (show 0 ≤ 8*s*j by positivity)
    (by linarith)
  obtain ⟨y,hy,hy',_⟩ := h.cross hr (show 0 ≤ D by linarith) hq
  have h1 := hE _ h.1 _ hx
  have h2 := hE _ hy _ h.1
  rw [Real.dist_eq, abs_le] at h1 h2
  let u := dist o p - 2*s - r + 3*r*i - s*j
  have hlo : dist o p - 2*s - r ≤ u := by dsimp [u]; linarith
  have hup : u ≤ dist o p - s - r := by dsimp [u]; linarith
  obtain ⟨z,hz,hzx⟩ := g o x u (by linarith [dist_triangle_left p y o]) (by linarith)
  have a := dist_triangle p z x
  have b := dist_triangle_right p z x
  exact ⟨z, by linarith, j, hz.symm ▸ hlo, hz.symm ▸ hup, hz, by linarith, by linarith⟩

theorem nat_gap {i j : ℕ} (hne : i ≠ j) {a : ℝ} (ha : 0 ≤ a) :
    a*i + a ≤ a*j ∨ a*j + a ≤ a*i := by
  rcases lt_or_gt_of_ne hne with h | h
  · left
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt h) ha
  · right
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt h) ha

theorem sample_unique {i j : ℕ} {x y : X}
    (hr : 0 < r) (hs : 8*r ≤ s)
    (hx : Sample o p r s i x) (hy : Sample o p r s j y) (h : dist x y ≤ 2*r) :
    i = j := by
  obtain ⟨a,_,_,ha,la,ua⟩ := hx
  obtain ⟨b,_,_,hb,lb,ub⟩ := hy
  have hab : a = b := by
    by_contra hn
    rcases nat_gap hn (show 0 ≤ 8*s by linarith) with h' | h' <;>
      linarith only [dist_triangle p x y, dist_triangle_right p x y,
        dist_comm x y, dist_triangle p y x, la,ua,lb,ub,h,h',hs,hr]
  subst b
  by_contra hn
  rcases nat_gap hn (show 0 ≤ 3*r by positivity) with h' | h' <;>
    linarith only [ha,hb,h,h',hr,dist_triangle o x y,dist_triangle_right o x y]

end Light
