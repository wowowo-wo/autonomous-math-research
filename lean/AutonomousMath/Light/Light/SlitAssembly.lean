import Light.SlitLayer
import Light.SlitLayout

namespace Light.Slit
variable {X : Type*} [MetricSpace X] {ρ C r mesh a b w : ℝ} {T : Set Point}

/-- Length inscribed on an uncut subinterval still bounds the distance
of its two labels in the final metric. -/
def Gaps (g : ℝ → X) (a b : ℝ) (T : Set Point) : Prop :=
  ∀ u v, a ≤ u → u < v → v ≤ b →
    (∀ p ∈ T, p.2 ≤ u ∨ v ≤ p.1) → dist (g u) (g v) ≤ v-u

theorem Layout.assemble (l : Layout mesh a b w T)
    {P : X → X → ℝ → Prop} {g : ℝ → X} (gaps : Gaps g a b T)
    (slits : ∀ p ∈ T, Layer (1/10*ρ) C P (g p.1) (g p.2) (p.2-p.1) (p.2-p.1)) :
    Layer (1/10*ρ) C P (g a) (g b) (b-a) w := by
  induction l with
  | @cell a b x y hx hy hz _ =>
    have l := gaps a x le_rfl hx (hy.trans hz).le (by simp)
    have r := gaps y b (hx.trans hy).le hz le_rfl (by simp)
    have slot : Layer (1/10*ρ) C P (g x) (g y) (y-x) (y-x) := slits (x,y) rfl
    have h := ((Layer.gap (sub_pos.mpr hx) l).append slot).append
      (Layer.gap (sub_pos.mpr hz) r)
    rwa [zero_add,add_zero,show (x-a)+(y-x)+(b-y) = b-a by ring] at h
  | @join a b c s t S U l u il iu =>
    rw [show c-a = (b-a)+(c-b) by ring]
    refine .append (il ?_ fun p h => slits p (.inl h)) (iu ?_ fun p h => slits p (.inr h))
    · intro x y hx hxy hy off
      refine gaps _ _ hx hxy (hy.trans u.positive.le) ?_
      rintro p (hp|hp)
      · exact off _ hp
      · exact .inr (hy.trans (u.internal _ hp).1.le)
    · intro x y hx hxy hy off
      refine gaps _ _ (l.positive.le.trans hx) hxy hy ?_
      rintro p (hp|hp)
      · exact .inl ((l.internal _ hp).2.2.1.le.trans hx)
      · exact off _ hp

/-- Geometric data at the time a slit was inserted, and the surviving
labels in the final space. The ambient space of the earlier metric is
allowed to vary from slit to slit. -/
def Saved (ρ C : ℝ) (P : X → X → ℝ → Prop) (x y : X) (L : ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (D : Inserted ρ L Y) (f : X → Y)
    (n : ℕ) (m : ℕ → X), 5*C ≤ n ∧ LipschitzWith 1 f ∧
    f x = D.ι (0,0) ∧ f y = D.ι (L,0) ∧
    (∀ i ≤ n, f (m i) = D.ι (mark ρ L n i)) ∧
    (∀ i < n, dist (m i) (m (i+1)) ≤
      gauge ρ 0 ((mark ρ L n (i+1)).2 - (mark ρ L n i).2)) ∧
    ∀ i ≤ n, P x (m i) (L/2) ∧ P (m i) y (L/2)

/-- A recorded sequence of insertions with its original slit coordinates.
No chain or separation test is part of the data. -/
def Drawing (ρ C r : ℝ) : ℕ → X → X → ℝ → Prop
  | 0 => fun x y L => 0 < L ∧ dist x y ≤ L
  | k+1 => fun x y L =>
    ∃ (mesh : ℝ) (T : Set Point) (g : ℝ → X),
      Layout mesh 0 L (r*L) T ∧ g 0 = x ∧ g L = y ∧ Gaps g 0 L T ∧
      ∀ p ∈ T, Saved ρ C (Drawing ρ C r k) (g p.1) (g p.2) (p.2-p.1)

theorem Drawing.rounds (hp : 0 < ρ) (hr : ρ ≤ 1) (c : 0 < C)
    {k : ℕ} {x y : X} {L : ℝ} (drawing : Drawing ρ C r k x y L) :
    Rounds (1/10*ρ) C r k x y L := by
  induction k generalizing x y L with
  | zero => exact drawing
  | succ k ih =>
    obtain ⟨mesh,T,g,layout,rfl,rfl,gaps,cuts⟩ := drawing
    refine ⟨r*L,le_rfl,?_⟩
    suffices Layer (1/10*ρ) C (Rounds (1/10*ρ) C r k) (g 0) (g L) (L-0) (r*L) by
      simpa using this
    refine layout.assemble gaps ?_
    intro p h
    obtain ⟨Y,inst,D,f,n,m,fine,proj,_,_,matchmark,steps,children⟩ := cuts p h
    exact D.layer hp hr (sub_pos.mpr (layout.internal p h).2.1) c fine f proj m matchmark
      steps (fun i hi => ⟨ih (children i hi).1,ih (children i hi).2⟩)

end Light.Slit
