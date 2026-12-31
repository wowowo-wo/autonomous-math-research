import OrbitRadius.GroupSpheres

namespace OrbitRadius.GroupExamples
open GroupDecoration

variable {n : ℕ} (s : Spec (antipodal n).metric)

private theorem first_bound (x y : Vertices n) : (antipodal n).metric.d x y ≤ 2 := by
  by_cases h : x = y
  · rw [h,(antipodal n).metric.refl]; norm_num
  exact ((antipodal n).limits h).2

private theorem layer_bounds (he : s.ε = 1/2) (c : Bounds pair s.metric)
    (x y : Bool × Vertices n) : c.q x y ≤ 2 ∨ c.q x y ≤ c.p x y + 1/4 := by
  obtain ⟨g,hg,hq⟩ := c.high x y
  obtain ⟨k,hk,hp⟩ := c.low x y
  obtain ⟨a,rfl,_⟩ := s.full hg
  obtain ⟨b,rfl,_⟩ := s.full hk
  rw [hq,hp]
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  cases i <;> cases j <;> simp only [shift_apply,Spec.metric,Spec.dist]
  · exact Or.inl (first_bound _ _)
  · right
    linarith [(s.range ((a*x)⁻¹*y)).2,(s.range ((b*x)⁻¹*y)).1]
  · right
    linarith [(s.range (y⁻¹*(a*x))).2,(s.range (y⁻¹*(b*x))).1]
  · left
    unfold Spec.tiny
    split <;> linarith

private theorem antipode (n : ℕ) : ∃ a : Vertices n, (antipodal n).metric.d a 1 = 2 := by
  let a : Vertices n := Multiplicative.ofAdd (1,0)
  have ne : a ≠ 1 := by
    intro h
    have k := congrArg (fun x : Vertices n => (Multiplicative.toAdd x).1) h
    exact one_ne_zero (show (1 : ZMod 2) = 0 from k)
  have nh : ¬ (antipodal n).edge a 1 := fun h => h.elim ne (fun e => e rfl)
  exact ⟨a,by simp only [Relation.metric,Relation.cost,ite_eq_right ne,ite_eq_right nh]⟩

theorem sphere_constants (he : s.ε = 1/2) (c : Bounds pair s.metric) :
    c.M = 2 ∧ c.A = 5/2 ∧ c.A < 2*c.M := by
  have ht : c.T = 1/2 := by
    obtain ⟨i,j,ne,e⟩ := c.diam
    simpa [pair,ne] using e.symm
  have hm : c.M = 2 := by
    apply le_antisymm
    · obtain ⟨g,hg,x,e⟩ := c.maxMov
      obtain ⟨a,rfl,_⟩ := s.full hg
      have h := (s.threshold a 1 2).mpr (first_bound a 1) x
      have hx : shift 1 x = x := by obtain ⟨i,y⟩ := x; simp [shift_apply]
      rw [hx] at h
      exact e.le.trans h
    obtain ⟨a,ha⟩ := antipode n
    have h := c.mov (s.shift_iso a) (false,1)
    rw [shift_apply,mul_one] at h
    exact ha.symm.le.trans h
  have hw : c.A = 5/2 := by
    apply le_antisymm
    · obtain ⟨x,y,e⟩ := c.maxWidth
      rcases layer_bounds s he c x y with h|h
      · linarith [le_max_left (0 : ℝ) (c.p x y - c.T)]
      · linarith [le_max_right (0 : ℝ) (c.p x y - c.T)]
    obtain ⟨g,hg,x,e⟩ := c.maxMov
    have w := c.width x x
    rw [max_eq_left (by linarith [c.pd x x,s.metric.refl x] : c.p x x - c.T ≤ 0)] at w
    linarith [c.le_q hg x x]
  exact ⟨hm,hw,by linarith⟩

theorem sphere_gap (n : ℕ) :
    ∃ s : Spec (antipodal n).metric,
      s.ε = 1/2 ∧ s.C = 4 ∧ Models (antipodal n) s.metric ∧
      ∀ c : Bounds pair s.metric, c.M = 2 ∧ c.A = 5/2 ∧ c.A < 2*c.M := by
  obtain ⟨s,he,hc,h⟩ := sphere_faces n
  exact ⟨s,he,hc,h,sphere_constants s he⟩

end OrbitRadius.GroupExamples
