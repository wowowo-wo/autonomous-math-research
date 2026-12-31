import OrbitRadius.Data

namespace OrbitRadius.GroupDecoration

variable {G : Type} [Group G]

structure Spec (m : Mat G) where
  invariant : ∀ a x y, m.d (a*x) (a*y) = m.d x y
  invariantRight : ∀ a x y, m.d (x*a) (y*a) = m.d x y
  ε : ℝ
  C : ℝ
  positive : 0 < ε
  gap : ε < C
  lower : ∀ x y, x ≠ y → ε < m.d x y
  upper : ∀ x y, m.d x y < C
  tag : G → ℝ
  inj : Function.Injective tag
  range : ∀ x, 0 ≤ tag x ∧ tag x ≤ ε/2

variable {m : Mat G} (s : Spec m)

namespace Spec
open Classical in
noncomputable def tiny (x y : G) : ℝ := if x = y then 0 else s.ε


private theorem tiny_nn (x y : G) : 0 ≤ s.tiny x y := by
  unfold tiny
  split <;> first | exact le_rfl | exact s.positive.le

private theorem tiny_sym (x y : G) : s.tiny x y = s.tiny y x := by
  unfold tiny
  rw [show x = y ↔ y = x from eq_comm]

private theorem tiny_upper (x y : G) : s.tiny x y ≤ s.ε := by
  unfold tiny
  split <;> first | exact le_rfl | exact s.positive.le

private theorem tiny_eq {x y : G} (h : x ≠ y) : s.tiny x y = s.ε := by simp [tiny,h]

private theorem tiny_tri (x y z : G) : s.tiny x z ≤ s.tiny x y + s.tiny y z := by
  by_cases h : x = y
  · subst y
    simp [tiny]
  exact (s.tiny_upper _ _).trans ((s.tiny_eq h).symm.le.trans (le_add_of_nonneg_right (s.tiny_nn _ _)))

noncomputable def dist : Bool × G → Bool × G → ℝ
  | (false,x), (false,y) => m.d x y
  | (true,x), (true,y) => s.tiny x y
  | (false,x), (true,y) => s.C + s.tag (x⁻¹ * y)
  | (true,x), (false,y) => s.C + s.tag (y⁻¹ * x)

private theorem left (x y z : G) :
    s.C + s.tag (x⁻¹ * z) ≤ m.d x y + (s.C + s.tag (y⁻¹ * z)) := by
  by_cases h : x = y
  · rw [h,m.refl,zero_add]
  linarith [s.positive,s.gap,s.lower x y h,(s.range (x⁻¹ * z)).2,(s.range (y⁻¹ * z)).1]

private theorem right (x y z : G) :
    s.C + s.tag (z⁻¹ * x) ≤ s.tiny x y + (s.C + s.tag (z⁻¹ * y)) := by
  by_cases h : x = y
  · subst y
    simp [tiny]
  linarith [s.positive,s.gap,s.tiny_eq h,(s.range (z⁻¹ * x)).2,(s.range (z⁻¹ * y)).1]

private theorem triangle (a b c : Bool × G) :
    s.dist a c ≤ s.dist a b + s.dist b c := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  obtain ⟨k,z⟩ := c
  cases i <;> cases j <;> cases k <;> simp only [dist]
  · exact m.tri _ _ _
  · exact s.left _ _ _
  · linarith [s.positive,s.gap,s.upper x z,(s.range (x⁻¹ * y)).1,(s.range (z⁻¹ * y)).1]
  · rw [add_comm (_ + _) (s.tiny y z), s.tiny_sym y z]
    exact s.right z y x
  · rw [add_comm (_ + _) (m.d y z), m.symm y z]
    exact s.left z y x
  · linarith [s.positive,s.gap,s.tiny_upper x z,(s.range (y⁻¹ * x)).1,(s.range (y⁻¹ * z)).1]
  · exact s.right _ _ _
  · exact s.tiny_tri _ _ _

noncomputable def metric : Mat (Bool × G) where
  d := s.dist
  refl := by
    rintro ⟨i,x⟩
    cases i <;> simp [dist,m.refl,tiny]
  symm := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    cases i <;> cases j <;> simp only [dist]
    · exact m.symm _ _
    · exact s.tiny_sym _ _
  pos := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    cases i <;> cases j <;> simp only [dist]
    · exact m.pos (fun e => h (Prod.ext rfl e))
    · linarith [s.positive,s.gap,(s.range (x⁻¹ * y)).1]
    · linarith [s.positive,s.gap,(s.range (y⁻¹ * x)).1]
    · rw [s.tiny_eq (show x ≠ y from fun e => h (Prod.ext rfl e))]
      exact s.positive
  tri := s.triangle

end Spec

def shift (a : G) : (Bool × G) ≃ (Bool × G) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft a)

theorem shift_apply (a : G) (i : Bool) (x : G) : shift a (i,x) = (i,a*x) := rfl

theorem shift_mul (a b : G) : shift (a*b) = (shift b).trans (shift a) := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  simp [shift_apply,mul_assoc]

namespace Spec

theorem shift_iso (a : G) : Iso s.metric (shift a) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  cases i <;> cases j <;>
    simp [shift_apply,metric,dist,s.invariant,mul_inv_rev, mul_assoc,tiny]
  by_cases h : x = y
  · subst y; simp
  simp [h,show a*x ≠ a*y from fun e => h (mul_left_cancel e)]

theorem displacement (a b : G) (x : G) :
    s.metric.d (shift a (false,x)) (shift b (false,x)) = m.d a b := by
  change m.d (a*x) (b*x) = _
  exact s.invariantRight x a b

theorem threshold (a b : G) (t : ℝ) :
    (∀ p, s.metric.d (shift a p) (shift b p) ≤ t) ↔ m.d a b ≤ t := by
  constructor
  · intro h
    exact (s.displacement a b 1).symm.le.trans (h (false,1))
  intro h
  rintro ⟨i,x⟩
  cases i
  · exact (s.displacement a b x).le.trans h
  change s.tiny (a*x) (b*x) ≤ t
  by_cases e : a = b
  · subst b
    simpa [tiny] using (m.nn a a).trans h
  exact (s.tiny_upper _ _).trans (by linarith [s.positive,s.gap,s.lower a b e])

private theorem layer [Nontrivial G] (p : Bool × G) :
    p.1 = true ↔ ∃ q, s.metric.d p q = s.ε := by
  obtain ⟨i,x⟩ := p
  cases i
  · constructor
    · intro h; contradiction
    rintro ⟨⟨j,y⟩,h⟩
    cases j <;> simp only [metric,dist] at h
    · by_cases e : x = y
      · rw [e,m.refl] at h
        exfalso; linarith [s.positive]
      linarith [s.positive,s.gap,s.lower x y e]
    linarith [s.positive,s.gap,(s.range (x⁻¹ * y)).1]
  constructor
  · intro _
    obtain ⟨y,h⟩ := exists_ne x
    exact ⟨(true,y),s.tiny_eq (Ne.symm h)⟩
  · intro _; rfl

theorem preserves_layer [Nontrivial G] {g} (hg : Iso s.metric g) (p : Bool × G) :
    (g p).1 = p.1 := by
  apply Bool.eq_iff_iff.mpr
  rw [s.layer, s.layer p]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨z,rfl⟩ := g.surjective q
    exact ⟨z,(hg p z).symm.trans h⟩
  · rintro ⟨z,h⟩
    exact ⟨g z,(hg p z).trans h⟩

theorem full [Nontrivial G] {g} (hg : Iso s.metric g) : ∃! a, g = shift a := by
  let v (i : Bool) (x : G) := (g (i,x)).2
  have ev (i : Bool) (x : G) : g (i,x) = (i,v i x) :=
    Prod.ext (s.preserves_layer hg (i,x)) rfl
  have eq (x y : G) : v true y = v false x * (x⁻¹ * y) := by
    have h := hg (false,x) (true,y)
    rw [ev,ev] at h
    change s.C + s.tag ((v false x)⁻¹ * v true y) = s.C + s.tag (x⁻¹ * y) at h
    exact (inv_mul_eq_iff_eq_mul.mp (s.inj (add_left_cancel h)))
  refine ⟨v false 1, ?_, ?_⟩
  · apply Equiv.ext
    rintro ⟨i,x⟩
    rw [ev,shift_apply]
    refine Prod.ext rfl ?_
    change v i x = v false 1 * x
    cases i
    · simpa using (eq x x).symm.trans (eq 1 x)
    · simpa using eq 1 x
  · intro b hb
    unfold v
    rw [hb,shift_apply]
    simp

end Spec
end OrbitRadius.GroupDecoration
