import OrbitRadius.Bridge
import OrbitRadius.FiniteBounds

namespace OrbitRadius

variable {Q I : Type} {d : Mat Q} {r : Mat Bool} {k : I → (Q ≃ Q)}

def Clique (d : Mat Q) (t : ℝ) (k : I → (Q ≃ Q)) : Prop :=
  ∀ i j x, d.d (k i x) (k j x) ≤ t

def Carries (r : Mat Bool) (k : I → (Q ≃ Q)) (f : Mat (Bool × Q)) : Prop :=
  ∀ i x, f.d (false,x) (true,k i x) ≤ r.d false true

theorem Carries.clique {f : Mat (Bool × Q)} (h : Carries r k f)
    (hd : Internal d f) : Clique d (2*r.d false true) k := by
  intro i j x
  have w := f.tri (true,k i x) (false,x) (true,k j x)
  rw [hd, f.symm (true,k i x)] at w
  linarith [h i x,h j x]

theorem Carries.realizes [Nonempty I] {f : Mat (Bool × Q)} (h : Carries r k f)
    (hd : Internal d f) (hk : ∀ i, Iso d (k i)) : Realizes r d f := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have same (b : Bool) :
      ∃ g, Iso d g ∧ ∀ x, f.d (b,x) (b,g x) ≤ r.d b b :=
    ⟨Equiv.refl _,fun _ _ => rfl,fun x => by simp [f.refl,r.refl]⟩
  refine ⟨hd,?_⟩
  rintro (_|_) (_|_)
  · exact same _
  · exact ⟨k i,hk i,h i⟩
  · refine ⟨(k i).symm,?_,?_⟩
    · intro x y
      simpa using (hk i ((k i).symm x) ((k i).symm y)).symm
    intro x
    rw [f.symm,r.symm]
    simpa using h i ((k i).symm x)
  exact same _

end OrbitRadius
