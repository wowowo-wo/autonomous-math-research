import OrbitRadius.Center
import OrbitRadius.Free
import OrbitRadius.Hausdorff
import OrbitRadius.FiniteBounds

namespace OrbitRadius

variable {B Q : Type} {r : Mat B} {d : Mat Q}

def Keeps (r : Mat B) (d : Mat Q) (f g : Mat (B × Q)) : Prop :=
  ∀ i j k, Iso d k → ∀ x, f.d (i,x) (j,k x) ≤ r.d i j → g.d (i,x) (j,k x) ≤ r.d i j

theorem Bounds.radius (c : Bounds r d) (R : ℝ) :
    ((∀ g, Realizes r d g → ∀ f, Realizes r d f → ∀ a b, f.d a b ≤ g.d a b + R)
      ↔ c.A ≤ R) ∧
    ((∃ f, Internal d f ∧ Error r d f R) ↔ c.A ≤ 2*R) ∧
    (∀ f, Error r d f R → c.A ≤ 2*R) ∧
    (∀ f, Realizes r d f →
      ((∃ g, Realizes r d g ∧ Keeps r d f g ∧ Error r d g R) ↔
        c.A ≤ 2*R ∧ c.M ≤ R)) := by
  refine ⟨⟨fun h => c.width_le h,?_⟩,⟨?_,c.free⟩,fun _ h => c.half h,?_⟩
  · rintro h g hg f hf ⟨i,x⟩ ⟨j,y⟩
    have m : max 0 (c.p x y - c.T) ≤ g.d (i,x) (j,y) :=
      (max_le_max le_rfl (sub_le_sub_left (c.rad i j) _)).trans (c.env hg i j x y).1
    linarith [(c.env hf i j x y).2,c.width x y,c.rad i j]
  · rintro ⟨_,_,he⟩
    exact c.half he
  intro f hf
  constructor
  · rintro ⟨_,hg,_,he⟩
    exact ⟨c.half he,c.movement hg he⟩
  rintro ⟨ha,hm⟩
  refine ⟨c.center f ha,c.feasible hf ha hm,?_,c.center_error f ha hm⟩
  intro i j k hk x
  apply c.preserve f ha
  exact le_antisymm ((c.p_le hk x (k x)).trans_eq (d.refl _)) (c.pn _ _)

end OrbitRadius
