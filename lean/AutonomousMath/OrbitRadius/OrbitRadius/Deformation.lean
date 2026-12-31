import OrbitRadius.Motion

namespace OrbitRadius.Bounds

variable {B Q : Type} {r : Mat B} {d : Mat Q} (c : Bounds r d) {R : ℝ}

theorem deformation (ha : c.A ≤ 2*R) (hm : c.M ≤ R)
    {f : Mat (B × Q)} (hf : Realizes r d f)
    (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) :
    let g := c.motion ha f t l u
    Realizes r d g ∧ Keeps r d f g ∧
    (∀ S, R ≤ S → Error r d f S → Error r d g S) ∧
    (c.Fixed R f → ∀ a b, g.d a b = f.d a b) ∧
    (t = 0 → ∀ a b, g.d a b = f.d a b) ∧
    (t = 1 → c.Fixed R g ∧ Error r d g R) := by
  dsimp only
  refine ⟨segment_realizes hf (c.feasible hf ha hm) (c.keeps_center ha f) t l u,
    segment_keeps (c.keeps_center ha f) t l u,?_,?_,?_,?_⟩
  · intro S hs he
    refine segment_error he ?_ t l u
    intro k hk a b
    obtain ⟨p,q⟩ := c.center_error f ha hm k hk a b
    constructor <;> linarith
  · intro h a b
    simp only [motion,segment,c.fixed_eq ha h a b]
    linarith
  · rintro rfl a b
    simp [motion,segment]
  rintro rfl
  constructor
  · intro a b
    simpa [motion,segment] using c.image ha f a b
  intro k hk a b
  simpa [motion,segment] using c.center_error f ha hm k hk a b

theorem joint (ha : c.A ≤ 2*R) (hm : c.M ≤ R) {f : Mat (B × Q)} (hf : Realizes r d f)
    (g : Mat (B × Q)) {e : ℝ} (h : Within f g e)
    (t s : ℝ) (lt : 0 ≤ t) (ut : t ≤ 1) (ls : 0 ≤ s) (us : s ≤ 1) :
    Within (c.motion ha f t lt ut) (c.motion ha g s ls us) (|t-s| * R + e) := by
  intro a b
  exact (abs_sub_le _ _ _).trans (add_le_add (c.speed ha hm hf t s lt ut ls us a b)
    ((c.slice ha f g s ls us a b).trans (h a b)))

end OrbitRadius.Bounds
