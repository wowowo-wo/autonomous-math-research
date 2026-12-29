import ShiftGraphs.Phase

/-! # Joining two colorings across a subset and its complement -/

namespace ShiftGraphs

variable {A : Type} {D : A → A → Prop} {n r C E : ℕ}
  {P : Word A → Prop} {c e : Word A → Fin 2}

/-- Consecutive visits to the subset are separated by at most two jumps and
one monochromatic chain in its complement. -/
theorem combine (h : On D n r C (fun x => ¬ P x) c)
    (g : On D n (C + 2 * r) E P e) : Colors D n r (E + 2 * (C + r)) 2 := by
  classical
  let f (x : Word A) := if P x then e x else c x
  let outside := Relation.ReflTransGen
    (fun u v => Near D n r u v ∧ c u = c v ∧ ¬ P v)
  let inside := Relation.ReflTransGen
    (fun u v => Near D n (C + 2 * r) u v ∧ e u = e v ∧ P v)
  let suffix (v y : Word A) := v = y ∨
    (¬ P y ∧ ∃ z, ¬ P z ∧ Near D n r v z ∧ outside z y)
  have valid {u v : Word A} {k : ℕ} (a : Near D n k u v) : Valid D n v := by
    obtain ⟨_, _, _, p⟩ := a
    exact p.valid.2
  have finish {v y : Word A} (vv : Valid D n v) (s : suffix v y) :
      Near D n (C + r) v y := by
    rcases s with rfl | ⟨_, z, pz, vz, zy⟩
    · exact .refl vv
    · exact (vz.trans (h z y (valid vz) pz zy)).increase (by omega)
  refine ⟨f, ?_⟩
  intro x y vx path
  -- Keep the first and last visits and the entire unfinished suffix.
  suffices (¬ P x ∧ ¬ P y ∧ outside x y) ∨
      ∃ u v, P u ∧ P v ∧ Near D n (C + r) x u ∧ inside u v ∧
        e v = f y ∧ suffix v y by
    rcases this with ⟨px, _, xy⟩ | ⟨u, v, pu, _, xu, uv, _, vy⟩
    · exact (h x y vx px xy).increase (by omega)
    · have a := g u v (valid xu) pu uv
      exact ((xu.trans a).trans (finish (valid a) vy)).increase (by omega)
  induction path with
  | refl =>
    by_cases px : P x
    · exact .inr ⟨x, x, px, px, .refl vx, .refl, by simp [f, px], .inl rfl⟩
    · exact .inl ⟨px, px, .refl⟩
  | @tail y w _ step ih =>
    obtain ⟨yw, eq⟩ := step
    change f y = f w at eq
    by_cases pw : P w
    · have ew : e w = f w := by simp [f, pw]
      right
      rcases ih with ⟨px, _, xy⟩ | ⟨u, v, pu, _, xu, uv, ev, vy⟩
      · exact ⟨w, w, pw, pw, (h x y vx px xy).trans yw, .refl, ew, .inl rfl⟩
      · have a := g u v (valid xu) pu uv
        have vw : Near D n (C + 2 * r) v w :=
          ((finish (valid a) vy).trans yw).increase (by omega)
        exact ⟨u, w, pu, pw, xu, uv.tail ⟨vw, ev.trans (eq.trans ew.symm), pw⟩,
          ew, .inl rfl⟩
    · have ce (py : ¬ P y) : c y = c w := by simpa [f, py, pw] using eq
      rcases ih with ⟨px, py, xy⟩ | ⟨u, v, pu, pv, xu, uv, ev, vy⟩
      · exact .inl ⟨px, pw, xy.tail ⟨yw, ce py, pw⟩⟩
      · refine .inr ⟨u, v, pu, pv, xu, uv, ev.trans eq, .inr ⟨pw, ?_⟩⟩
        rcases vy with rfl | ⟨py, z, pz, vz, zy⟩
        · exact ⟨w, pw, yw, .refl⟩
        · exact ⟨z, pz, vz, zy.tail ⟨yw, ce py, pw⟩⟩

end ShiftGraphs
