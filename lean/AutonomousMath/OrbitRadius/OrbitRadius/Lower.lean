import OrbitRadius.Envelope
import OrbitRadius.Orbit

namespace OrbitRadius
variable {B Q : Type}

def Error (r : Mat B) (d : Mat Q) (f : Mat (B × Q)) (R : ℝ) : Prop :=
  ∀ g, Realizes r d g → ∀ a b, f.d a b ≤ g.d a b + R ∧ g.d a b ≤ f.d a b + R

variable {r : Mat B} {d : Mat Q} {f : Mat (B × Q)} {R : ℝ}

theorem Bounds.width_le (c : Bounds r d)
    (h : ∀ g, Realizes r d g → ∀ f, Realizes r d f → ∀ a b, f.d a b ≤ g.d a b + R) :
    c.A ≤ R := by
  obtain ⟨i,j,ne,ht⟩ := c.diam
  obtain ⟨x,y,hw⟩ := c.maxWidth
  obtain ⟨F,hF,hq⟩ := c.ceiling i j ne x y
  by_contra! hr
  let s := max 0 (c.p x y - c.T) + (c.A - R) / 2
  have hs : 0 < s := by
    unfold s
    linarith [le_max_left (0 : ℝ) (c.p x y - c.T)]
  have hl : c.p x y ≤ s + r.d i j := by
    unfold s
    linarith [le_max_right (0 : ℝ) (c.p x y - c.T)]
  obtain ⟨G,hG,hp⟩ := c.floor i j ne x y s hs hl
  unfold s at hp
  linarith [h G hG F hF (i,x) (j,y)]

theorem Bounds.half (c : Bounds r d) (he : Error r d f R) : c.A ≤ 2*R := by
  apply c.width_le
  intro G hG F hF a b
  linarith [(he G hG a b).1, (he F hF a b).2]

theorem Bounds.movement (c : Bounds r d) (hf : Realizes r d f) (he : Error r d f R) :
    c.M ≤ R := by
  obtain ⟨i,j,ne,_⟩ := c.diam
  obtain ⟨g,hg,x,hm⟩ := c.maxMov
  obtain ⟨k,hk,hf'⟩ := hf.2 i j
  obtain ⟨F,hF,hq⟩ := c.ceiling i j ne x (k x)
  have h := c.le_q (hg.mul hk) x (k x)
  rw [Equiv.trans_apply, hk] at h
  linarith [hf' x, (he F hF (i,x) (j,k x)).2]

end OrbitRadius
