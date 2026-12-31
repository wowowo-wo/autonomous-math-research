import OrbitRadius.Shortcut
import OrbitRadius.Data

namespace OrbitRadius
variable {B Q : Type} {r : Mat B} {d : Mat Q}

private theorem renameOne {f : Mat (B × Q)} (hi : Internal d f)
    (hf : ∀ i j a b, f.d (i,a) (j,b) ≤ r.d i j + d.d a b)
    {g : Q ≃ Q} (hg : Iso d g) (i j : B) (h : i ≠ j) (x y : Q) :
    ∃ F, Realizes r d F ∧ F.d (i,x) (j,y) = f.d (i,g x) (j,y) := by
  classical
  let a (k : B) : Q ≃ Q := if k = i then g else Equiv.refl Q
  have ha (k : B) : Iso d (a k) := by
    unfold a
    split
    · exact hg
    · exact fun _ _ => rfl
  let e (p : B × Q) : B × Q := (p.1, a p.1 p.2)
  have inj : Function.Injective e := by
    rintro ⟨k,b⟩ ⟨l,c⟩ he
    obtain ⟨rfl,he'⟩ := Prod.mk.inj he
    exact Prod.ext rfl ((a k).injective he')
  let F : Mat (B × Q) := {
    d := fun p q => f.d (e p) (e q)
    refl := fun _ => f.refl _
    symm := fun _ _ => f.symm _ _
    pos := fun h' => f.pos (fun eq => h' (inj eq))
    tri := fun _ _ _ => f.tri _ _ _ }
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro k b c
    exact (hi k _ _).trans (ha k b c)
  · intro k l
    refine ⟨(a k).trans (a l).symm, ?_, ?_⟩
    · intro b c
      rw [← ha l]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, ha k b c]
    · intro b
      apply (hf k l (a k b) (a l (((a k).trans (a l).symm) b))).trans
      simp [d.refl]
  · simp [F,e,a,h.symm]

theorem Bounds.ceiling (c : Bounds r d) (i j : B) (h : i ≠ j) (x y : Q) :
    ∃ f, Realizes r d f ∧ f.d (i,x) (j,y) = c.q x y + r.d i j := by
  obtain ⟨g,hg,eq⟩ := c.high x y
  have hi : Internal d (sumMat r d) := by
    intro k a b
    simp [sumMat,r.refl]
  obtain ⟨F,hF,e⟩ := renameOne (r := r) hi (fun _ _ _ _ => le_rfl) hg i j h x y
  exact ⟨F,hF,e.trans (by rw [eq,add_comm]; rfl)⟩

theorem Bounds.floor (c : Bounds r d) (i j : B) (h : i ≠ j) (x y : Q)
    (s : ℝ) (hs : 0 < s) (hl : c.p x y ≤ s + r.d i j) :
    ∃ f, Realizes r d f ∧ f.d (i,x) (j,y) ≤ s := by
  obtain ⟨g,hg,eq⟩ := c.low x y
  rw [eq] at hl
  obtain ⟨f,hi,hf,hs'⟩ := shortcut_floor r d i j (g x) y s hs hl
  obtain ⟨F,hF,e⟩ := renameOne hi hf hg i j h x y
  exact ⟨F,hF,e.le.trans hs'⟩

end OrbitRadius
