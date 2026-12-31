import OrbitRadius.GroupCayley

namespace OrbitRadius.GroupExamples

noncomputable def pair : Mat Bool where
  d x y := if x = y then 0 else 1/2
  refl x := by simp
  symm := by rintro (_|_) (_|_) <;> rfl
  pos := by intro x y h; rw [ite_eq_right h];norm_num
  tri := by rintro (_|_) (_|_) (_|_) <;> norm_num

open GroupDecoration

def Models {G : Type} [Group G] (E : Relation G) (d : Mat (Bool × G)) : Prop :=
  (∀ a : G, Iso d (shift a)) ∧
  (∀ g, Iso d g → ∃! a, g = shift a) ∧
  ∀ (c : Bounds pair d) (R : ℝ), c.A ≤ 2*R → c.M ≤ R →
    ∀ (I : Type) [Finite I] [Nonempty I] (a : I → G),
      ((∃ f, Realizes pair d f ∧ c.Fixed R f ∧ Error pair d f R ∧
        Carries pair (fun i => shift (a i)) f) ↔ ∀ i j, E.edge (a i) (a j))

theorem Relation.models {G : Type} [Group G] [Finite G] [Nontrivial G]
    (E : Relation G) : ∃ s : Spec E.metric, s.ε = 1/2 ∧ s.C = 4 ∧ Models E s.metric := by
  obtain ⟨s,he,hc⟩ := E.decorated
  refine ⟨s,he,hc,s.shift_iso,fun _ h => s.full h,?_⟩
  intro c R ha hm I _ _ a
  rw [c.nerve ha hm (fun i => s.shift_iso (a i))]
  unfold Clique
  have t : 2*pair.d false true = 1 := by norm_num [pair]
  rw [t]
  exact forall_congr' (fun i => forall_congr' (fun j =>
    (s.threshold (a i) (a j) 1).trans (E.test (a i) (a j))))

end OrbitRadius.GroupExamples
