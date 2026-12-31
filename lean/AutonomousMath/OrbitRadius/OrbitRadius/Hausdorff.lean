import OrbitRadius.Data
import OrbitRadius.Orbit

namespace OrbitRadius
variable {B Q : Type}

inductive Chain (E : B → B → Prop) (r : Mat B) : B → B → Prop
  | stationary (i : B) : Chain E r i i
  | edge {i j : B} : E i j → Chain E r i j
  | concat {i j k : B} : Chain E r i j → Chain E r j k →
      r.d i k = r.d i j + r.d j k → Chain E r i k

def Near (f : Mat (B × Q)) (i j : B) (t : ℝ) : Prop :=
  ∀ x, ∃ y, f.d (i,x) (j,y) ≤ t

def Observed (E : B → B → Prop) (r : Mat B) (d : Mat Q) (f : Mat (B × Q)) : Prop :=
  Internal d f ∧ ∀ i j, E i j → Near f i j (r.d i j) ∧ Near f j i (r.d i j)

variable {E : B → B → Prop} {r : Mat B} {d : Mat Q} {f : Mat (B × Q)}
  {i j : B} {t : ℝ}

theorem near_unique (hi : Internal d f)
    (sep : ∀ x y, x ≠ y → 2*t < d.d x y) {x y z : Q}
    (hy : f.d (i,x) (j,y) ≤ t) (hz : f.d (i,x) (j,z) ≤ t) : y = z := by
  by_contra h
  have ht := f.tri (j,y) (i,x) (j,z)
  rw [hi, f.symm (j,y)] at ht
  linarith [sep y z h]

theorem near_matching (hi : Internal d f) (h : Near f i j t) (h' : Near f j i t)
    (sep : ∀ x y, x ≠ y → 2*t < d.d x y)
    (rigid : ∀ g : Q ≃ Q, (∀ x y, |d.d (g x) (g y) - d.d x y| ≤ 2*t) → Iso d g) :
    ∃! g : Q ≃ Q, Iso d g ∧ ∀ x, f.d (i,x) (j,g x) ≤ t := by
  let a (x : Q) := (h x).choose
  let b (y : Q) := (h' y).choose
  have ha (x : Q) : f.d (i,x) (j,a x) ≤ t := (h x).choose_spec
  have hb (y : Q) : f.d (j,y) (i,b y) ≤ t := (h' y).choose_spec
  let g : Q ≃ Q := {
    toFun := a
    invFun := b
    left_inv := fun x => near_unique hi sep (hb (a x)) (by rw [f.symm]; exact ha x)
    right_inv := fun y => near_unique hi sep (ha (b y)) (by rw [f.symm]; exact hb y) }
  refine ⟨g, ⟨rigid g ?_, ha⟩, ?_⟩
  · intro x y
    have hx : f.d (i,x) (j,g x) ≤ t := ha x
    have hy : f.d (i,y) (j,g y) ≤ t := ha y
    have hu := f.tri (j,g x) (i,x) (j,g y)
    have hv := f.tri (i,x) (i,y) (j,g y)
    have hl := f.tri (i,x) (j,g x) (i,y)
    have hw := f.tri (j,g x) (j,g y) (i,y)
    rw [hi, f.symm (j,g x) (i,x)] at hu
    rw [hi] at hv hl
    rw [hi, f.symm (j,g y) (i,y)] at hw
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro k hk
    exact Equiv.ext fun x => near_unique hi sep (hk.2 x) (ha x)

theorem observed_iff_realizes
    (paths : ∀ u v, Chain E r u v)
    (sep : ∀ u v, E u v → ∀ x y, x ≠ y → 2*r.d u v < d.d x y)
    (rigid : ∀ u v, E u v → ∀ g : Q ≃ Q,
      (∀ x y, |d.d (g x) (g y) - d.d x y| ≤ 2*r.d u v) → Iso d g) :
    Observed E r d f ↔ Realizes r d f := by
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,?_⟩
    intro u v
    induction paths u v with
    | stationary i =>
      refine ⟨Equiv.refl _, fun _ _ => rfl, ?_⟩
      intro x
      simp [f.refl,r.refl]
    | @edge i j e =>
      obtain ⟨a,b⟩ := h i j e
      exact (near_matching hi a b (sep i j e) (rigid i j e)).exists
    | @concat i j k _ _ eq left right =>
      obtain ⟨g,hg,ag⟩ := left
      obtain ⟨l,hl,al⟩ := right
      refine ⟨g.trans l, hg.mul hl, ?_⟩
      intro x
      rw [eq,Equiv.trans_apply]
      exact (f.tri _ (j,g x) _).trans (add_le_add (ag x) (al (g x)))
  · rintro ⟨hi,h⟩
    refine ⟨hi,?_⟩
    intro u v _
    obtain ⟨g,_,a⟩ := h u v
    obtain ⟨l,_,b⟩ := h v u
    rw [r.symm v u] at b
    exact ⟨fun x => ⟨g x,a x⟩,fun y => ⟨l y,b y⟩⟩

end OrbitRadius
