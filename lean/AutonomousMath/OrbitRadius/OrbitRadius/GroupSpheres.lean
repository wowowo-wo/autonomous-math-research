import OrbitRadius.GroupFaces
import Mathlib.Data.ZMod.Basic

namespace OrbitRadius.GroupExamples

abbrev Vertices (n : ℕ) := Multiplicative (ZMod 2 × ZMod (n+1))

def antipodal (n : ℕ) : Relation (Vertices n) where
  edge x y := x = y ∨ (Multiplicative.toAdd x).2 ≠ (Multiplicative.toAdd y).2
  refl _ := Or.inl rfl
  sym x y := by rw [eq_comm (a := x),ne_comm (a := (Multiplicative.toAdd x).2)]
  inv a x y := by simp
  invRight a x y := by simp

theorem sphere_faces (n : ℕ) :
    ∃ s : GroupDecoration.Spec (antipodal n).metric,
      s.ε = 1/2 ∧ s.C = 4 ∧ Models (antipodal n) s.metric := by
  let _ : Finite (Vertices n) := inferInstanceAs (Finite (ZMod 2 × ZMod (n+1)))
  exact (antipodal n).models

end OrbitRadius.GroupExamples
