import PlanarHull.Hull

/-! # Injectivity and rigidity of the extremal-function model

The same simultaneous extension argument proves the nonexpansive
extension property and the intersection of arbitrary compatible balls.
-/

namespace PlanarHull.Hull
variable {A I : Type*} {w : ℤ → ℕ} {r : A → A → ℝ}

/-- A one-sided bound suffices to control the supremum distance. -/
theorem directed {f g : Hull w} {t : ℝ} (h : ∀ p, f.val p ≤ g.val p + t) :
    hullDist f g ≤ t := by
  apply hullDist_le
  intro p
  apply abs_sub_le_iff.mpr
  refine ⟨by linarith [h p],?_⟩
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨q,hq⟩ := g.property.2 p ε he
  linarith [f.property.1 p q, h q]

theorem coincide {f g : Hull w} (h : ∀ p, f.val p ≤ g.val p) : f = g := by
  apply dist_eq_zero.mp
  exact le_antisymm (directed (by simpa only [add_zero] using h)) dist_nonneg

/-- Every nonexpansive self-map fixing the grid pointwise is the identity. -/
theorem rigid (g : Hull w → Hull w) (lip : ∀ f h, hullDist (g f) (g h) ≤ hullDist f h)
    (fixes : ∀ p, g (vertex w p) = vertex w p) : ∀ f, g f = f := by
  intro f
  refine coincide fun p => ?_
  simpa only [fixes,hull_anchor] using lip f (vertex w p)

private theorem cover (f g : Hull w) (x y : Pt) :
    dist w x y ≤ f.val x + g.val y + hullDist f g := by
  linarith [f.property.1 x y, (abs_le.mp (eval_le f g y)).2]

/-- A nonexpansive map on any subspace extends to the ambient space.
The family of points `i` may have repetitions. -/
theorem extend (m : Metric r) (i : I → A) (f : I → Hull w)
    (lip : ∀ a b, hullDist (f a) (f b) ≤ r (i a) (i b)) :
    ∃ g : A → Hull w, (∀ a, g (i a) = f a) ∧ ∀ x y, hullDist (g x) (g y) ≤ r x y := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    refine ⟨fun _ => vertex w (0,0),fun a => isEmptyElim a,?_⟩
    intro x y
    rw [(hullMetric w).diag]
    linarith [m.diag x, m.sym x y, m.tri x y x]
  | inr full =>
    let u (x : A) (p : I × Pt) := (f p.1).val p.2 + r x (i p.1)
    have bound (x y : A) (p q : I × Pt) :
        dist w p.2 q.2 ≤ u x p + u y q + r x y := by
      unfold u
      linarith only [cover (f p.1) (f q.1) p.2 q.2, lip p.1 q.1,
        m.tri (i p.1) x (i q.1), m.tri x y (i q.1), m.sym x (i p.1)]
    obtain ⟨G,hG,le,t⟩ := lift m Prod.snd u bound
    refine ⟨fun a => ⟨G a,hG a⟩,?_,fun x y => hullDist_le _ _ (t x y)⟩
    intro a
    apply coincide
    intro p
    simpa only [u,m.diag,add_zero] using le (i a) (a,p)

/-- Arbitrary families of pairwise compatible closed balls intersect. -/
theorem intersection (f : I → Hull w) (radius : I → ℝ)
    (ok : ∀ a b, hullDist (f a) (f b) ≤ radius a + radius b) :
    ∃ g : Hull w, ∀ a, hullDist g (f a) ≤ radius a := by
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨vertex w (0,0),fun a => isEmptyElim a⟩
  | inr full =>
    let u (_ : Unit) (p : I × Pt) := (f p.1).val p.2 + radius p.1
    have m : Metric (fun _ _ : Unit => (0:ℝ)) :=
      ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => by simp⟩
    have bound (x y : Unit) (p q : I × Pt) :
        dist w p.2 q.2 ≤ u x p + u y q + 0 := by
      unfold u
      linarith only [cover (f p.1) (f q.1) p.2 q.2, ok p.1 q.1]
    obtain ⟨G,hG,le,_⟩ := lift m Prod.snd u bound
    exact ⟨⟨G (),hG ()⟩,fun a => directed fun p => le () (a,p)⟩

/-- A nonexpansive map on the hull preserving distances on the embedded
grid must preserve every distance. -/
theorem essential (m : Metric r) (f : Hull w → A)
    (lip : ∀ a b, r (f a) (f b) ≤ hullDist a b)
    (grid : ∀ p q, r (f (vertex w p)) (f (vertex w q)) = dist w p q) :
    ∀ a b, r (f a) (f b) = hullDist a b := by
  obtain ⟨g,fixes,contract⟩ := extend m (fun p => f (vertex w p)) (vertex w)
    (fun p q => by rw [grid,vertex_dist])
  have back : ∀ a, g (f a) = a := rigid (fun a => g (f a))
    (fun a b => (contract _ _).trans (lip a b)) fixes
  intro a b
  exact le_antisymm (lip a b) (by simpa only [back] using contract (f a) (f b))

end PlanarHull.Hull

namespace PlanarHull
variable {A : Type*} {w : ℤ → ℕ} {r : A → A → ℝ}

/-- Nonexpansive extension for spaces in the same universe as the grid
hull. The target may lie in a larger universe. -/
def InjectiveMetric (r : A → A → ℝ) : Prop :=
  ∀ {B I : Type} {s : B → B → ℝ}, Metric s → ∀ (i : I → B) (f : I → A),
    (∀ a b, r (f a) (f b) ≤ s (i a) (i b)) →
      ∃ g : B → A, (∀ a, g (i a) = f a) ∧ ∀ x y, r (g x) (g y) ≤ s x y

theorem Hull.injective (w : ℤ → ℕ) : InjectiveMetric (@hullDist w) :=
  fun m i f => Hull.extend m i f

/-- The original hull embeds isometrically over the grid in any
injective extension of the original metric. -/
theorem Hull.embed (m : Metric r) (inj : InjectiveMetric r)
    (j : Pt → A) (grid : ∀ p q, r (j p) (j q) = dist w p q) :
    ∃ f : Hull w → A, (∀ p, f (vertex w p) = j p) ∧
      ∀ a b, r (f a) (f b) = hullDist a b := by
  obtain ⟨f,fixes,lip⟩ := inj (hullMetric w) (vertex w) j
    (fun p q => by rw [grid,vertex_dist])
  exact ⟨f,fixes,essential m f lip (fun p q => by rw [fixes,fixes,grid])⟩

theorem Hull.isometryExtension [MetricSpace A] (inj : InjectiveMetric (@Dist.dist A _))
    (j : Pt → A) (grid : ∀ p q, Dist.dist (j p) (j q) = dist w p q) :
    ∃ f : Hull w → A, Isometry f ∧ ∀ p, f (vertex w p) = j p := by
  have m : Metric (@Dist.dist A _) :=
    ⟨_root_.dist_self,_root_.dist_comm,_root_.dist_triangle⟩
  obtain ⟨f,h,k⟩ := Hull.embed m inj j grid
  exact ⟨f,isometry_iff_dist_eq.mpr k,h⟩

end PlanarHull
