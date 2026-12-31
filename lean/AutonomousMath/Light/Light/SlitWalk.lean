import Light.SlitGauge

namespace Light.Slit
variable {X : Type*} [MetricSpace X] {ρ L : ℝ}

/-- Paths in a glued disk can use chords in the disk, or arbitrary exterior
pieces whose initial point is off its interior. Exterior costs need only be
nonnegative. This permits outside shortcuts between arbitrary boundary points. -/
inductive Broken (ρ L : ℝ) (ι : Point → X) (exterior : X → X → ℝ → Prop) (a : X) : X → ℝ → Prop
  | nil : Broken ρ L ι exterior a a 0
  | chord {p q : Point} {u : ℝ} (prev : Broken ρ L ι exterior a (ι p) u)
      (start : inside ρ L p) (stop : inside ρ L q) :
      Broken ρ L ι exterior a (ι q) (u + gauge ρ (q.1-p.1) (q.2-p.2))
  | outside {b c : X} {u v : ℝ} (prev : Broken ρ L ι exterior a b u)
      (off : ∀ p, core ρ L p → ι p ≠ b) (hv : 0 ≤ v) (edge : exterior b c v) :
      Broken ρ L ι exterior a c (u+v)

/-- A single glued piece with the distance induced by broken paths.
The map is used only on the closed diamond. -/
structure Inserted (ρ L : ℝ) (X : Type*) [MetricSpace X] where
  ι : Point → X
  exterior : X → X → ℝ → Prop
  embed : ∀ p q, core ρ L p → inside ρ L q → ι p = ι q → p = q
  chord : ∀ p q, inside ρ L p → inside ρ L q →
    dist (ι p) (ι q) ≤ gauge ρ (q.1-p.1) (q.2-p.2)
  approx : ∀ x y : X, ∀ r : ℝ, dist x y < r → ∃ u < r, Broken ρ L ι exterior x y u

def window (ρ L u : ℝ) (p : Point) : Prop :=
  |p.1 - L/2| ≤ u ∧ |p.2 + ρ*L/8| ≤ 2*u

theorem window_core {p : Point} {u : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1)
    (h : window ρ L u p) (small : u < ρ*L/10) : core ρ L p := by
  have hu := (abs_nonneg _).trans h.1
  have hm := mul_le_of_le_one_left hu hr
  obtain ⟨left,right⟩ := abs_le.mp h.1
  obtain ⟨bottom,top⟩ := abs_le.mp h.2
  have hl := mul_le_mul_of_nonneg_left left hp.le
  have ht := mul_le_mul_of_nonneg_left right hp.le
  have ha : 0 < ρ*p.1 := by linarith
  have hb : ρ*p.1 < ρ*L := by linarith
  refine ⟨pos_of_mul_pos_right ha hp.le, lt_of_mul_lt_mul_left hb hp.le, ?_⟩
  rcases min_choice p.1 (L - p.1) with e|e <;> rw [e] <;> apply abs_lt.mpr <;>
    constructor <;> linarith

variable (D : Inserted ρ L X) {n : ℕ}

theorem Inserted.confinement (hp : 0 < ρ) (hr : ρ ≤ 1)
    {x : X} {u : ℝ} (path : Broken ρ L D.ι D.exterior (D.ι (mark ρ L n 0)) x u)
    (small : u < ρ*L/10) : ∃ p, D.ι p = x ∧ window ρ L u p := by
  induction path with
  | nil =>
    refine ⟨_,rfl,?_⟩
    simp [window,mark]
  | @outside b c u v _ off hv _ ih =>
    obtain ⟨p,eq,w⟩ := ih (by linarith)
    exact False.elim (off p (window_core hp hr w (by linarith)) eq)
  | @chord p q u _ start _ ih =>
    have hx : |q.1-p.1| ≤ gauge ρ (q.1-p.1) (q.2-p.2) := le_max_left _ _
    have hy := gauge_height hp hr (q.1-p.1) (q.2-p.2)
    have hs := (le_add_of_nonneg_right ((abs_nonneg _).trans hx)).trans_lt small
    obtain ⟨z,eq,w⟩ := ih hs
    obtain rfl := D.embed z p (window_core hp hr w hs) start eq
    refine ⟨q,rfl,?_⟩
    obtain ⟨xl,xr⟩ := abs_le.mp hx
    obtain ⟨yl,yr⟩ := abs_le.mp hy
    obtain ⟨al,ar⟩ := abs_le.mp w.1
    obtain ⟨bl,br⟩ := abs_le.mp w.2
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem Inserted.extreme (hp : 0 < ρ) (hr : ρ ≤ 1) (hl : 0 < L) (hn : 0 < n) :
    ρ*L/10 ≤ dist (D.ι (mark ρ L n 0)) (D.ι (mark ρ L n n)) := by
  by_contra! fail
  obtain ⟨u,hu,hpath⟩ := D.approx _ _ _ fail
  obtain ⟨p,e,w⟩ := D.confinement hp hr hpath hu
  have hy := (abs_le.mp w.2).2
  rw [D.embed _ _ (window_core hp hr w hu) (mark_inside hp hl hn le_rfl) e,
    mark_end _ _ hn] at hy
  linarith [mul_pos hp hl]

end Light.Slit
