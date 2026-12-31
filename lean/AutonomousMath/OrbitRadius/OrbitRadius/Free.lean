import OrbitRadius.Lower
import OrbitRadius.Width

namespace OrbitRadius.Bounds
variable {B Q : Type} {r : Mat B} {d : Mat Q} {R : ℝ}

theorem free (c : Bounds r d) (ha : c.A ≤ 2*R) :
    ∃ f, Internal d f ∧ Error r d f R := by
  classical
  let H (x y : Q) := R + max 0 (c.p x y - c.T)
  have hr := c.positive ha
  have hs (x y : Q) : H x y = H y x := by unfold H; rw [c.ps]
  have hb (x y : Q) : R ≤ H x y := le_add_of_nonneg_right (le_max_left _ _)
  have hp (x y : Q) : R + (c.p x y - c.T) ≤ H x y :=
    add_le_add_right (le_max_right _ _) _
  have mixed (x y z : Q) : H x z ≤ d.d x y + H y z := by
    change R + max 0 (c.p x z - c.T) ≤ _
    rw [← le_sub_iff_add_le']
    exact max_le (by linarith [d.nn x y,hb y z]) (by linarith [hp y z,c.pt x y z,c.pd x y])
  have two (x y z : Q) : d.d x z ≤ H x y + H y z ∧ H x z ≤ H x y + H y z := by
    have h₀ : 2*R ≤ H x y + H y z := by linarith [hb x y,hb y z]
    have h₁ : c.p x z + 2*(R-c.T) ≤ H x y + H y z := by
      linarith [hp x y,hp y z,c.pt x y z]
    constructor
    · apply (c.dq x z).trans
      exact (c.common ha x z).elim (fun h => h.trans h₀) (fun h => h.trans h₁)
    · change R + max 0 (c.p x z - c.T) ≤ _
      rw [← le_sub_iff_add_le']
      apply max_le (by linarith)
      rcases lt_or_ge R c.T with h|h
      · linarith [c.small ha h x z]
      · linarith
  let D (a b : B × Q) := if a.1 = b.1 then d.d a.2 b.2 else H a.2 b.2
  have sym (a b : B × Q) : D a b = D b a := by
    unfold D
    rw [(show a.1 = b.1 ↔ b.1 = a.1 from eq_comm), d.symm, hs]
  have tri (a b e : B × Q) : D a e ≤ D a b + D b e := by
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    obtain ⟨k,z⟩ := e
    by_cases h : i = j
    · subst j
      by_cases w : i = k
      · subst k
        simpa [D] using d.tri x y z
      · simpa [D,w] using mixed x y z
    by_cases w : j = k
    · subst k
      rw [sym (i,x) (j,z), sym (i,x) (j,y), sym (j,y) (j,z), add_comm]
      simpa [D,Ne.symm h] using mixed z y x
    simp only [D, ite_eq_right h, ite_eq_right w]
    split
    · exact (two x y z).1
    · exact (two x y z).2
  have pos : ∀ {a b : B × Q}, a ≠ b → 0 < D a b := by
    intro a b ne
    unfold D
    split
    · rename_i h
      exact d.pos (fun e => ne (Prod.ext h e))
    · exact hr.trans_le (hb _ _)
  let f : Mat (B × Q) := ⟨D, fun a => by simp [D,d.refl], sym, pos, tri⟩
  have hi : Internal d f := by intro i x y; simp [f,D]
  refine ⟨f,hi,?_⟩
  rintro g hg ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    rw [hi,hg.1]
    exact ⟨le_add_of_nonneg_right hr.le, le_add_of_nonneg_right hr.le⟩
  obtain ⟨lo,up⟩ := c.env hg i j x y
  simp only [f,D,ite_eq_right h,H]
  have hh : max 0 (c.p x y - c.T) ≤ g.d (i,x) (j,y) :=
    (max_le_max le_rfl (sub_le_sub_left (c.rad i j) _)).trans lo
  constructor
  · linarith
  · linarith [c.range x y ha,c.rad i j]

end OrbitRadius.Bounds
