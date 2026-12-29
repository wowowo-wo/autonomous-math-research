import PlanarHull.Terminals

/-! # All monotone profiles of slope at most one fit the paired distances -/


namespace PlanarHull
noncomputable section


variable {A : Type*} {w : ℤ → ℕ} {D : ℕ} {r : A → A → ℝ}
def tip (D : ℕ) : Index D := ⟨D,by omega⟩

/-- Profiles may start below zero if their final height compensates. -/
structure SignedRamp (g : Index D → ℝ) : Prop where
  lower : ∀ i, 0 ≤ g i + g (tip D)
  top : ∀ i, g i ≤ D
  mono : Monotone g
  rise : ∀ i j, i ≤ j → g j - g i ≤ (j.val:ℝ) - i.val

theorem Ramp.signed {g : Index D → ℝ} (h : Ramp g) : SignedRamp g :=
  ⟨fun i => add_nonneg (h.nn i) (h.nn _),h.top,h.mono,h.rise⟩

namespace Band
variable (B : Band w D) {g : Index D → ℝ}

theorem separated_L (h : SignedRamp g) (i j : Index D) :
    dist w (B.L i) (B.L j) ≤ B.u g i + B.u g j := by
  wlog le : i ≤ j generalizing i j
  · rw [dist_comm,add_comm]
    exact this _ _ (le_of_not_ge le)
  rw [B.left le,u,u,H]
  have hj : (j.val:ℝ) ≤ D := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have upper : g (tip D) - g j ≤ (D:ℝ) - j.val :=
    h.rise j (tip D) (Nat.le_of_lt_succ j.isLt)
  linarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) B.m),h.lower i]

theorem separated_R (h : SignedRamp g) (i j : Index D) :
    dist w (B.R i) (B.R j) ≤ B.v g i + B.v g j := by
  wlog le : i ≤ j generalizing i j
  · rw [dist_comm,add_comm]
    exact this _ _ (le_of_not_ge le)
  rw [B.right le,v,v,H]
  linarith [h.top i,h.top j,show (0:ℝ) ≤ (D:ℝ)*B.m by positivity,
    show (0:ℝ) ≤ i.val*(B.m+1:ℝ) by positivity]

theorem separated_LR (h : SignedRamp g) (i j : Index D) :
    dist w (B.L i) (B.R j) ≤ B.u g i + B.v g j := by
  rw [B.cross,u,v]
  rcases le_total i j with le|le
  · linarith [h.rise i j le,min_le_right ((j.val:ℝ)-i.val) 0]
  linarith [h.mono le,min_le_left ((j.val:ℝ)-i.val) 0]

def point : Bool × Index D → Pt
  | (false,i) => B.L i
  | (true,i) => B.R i

def label (g : Index D → ℝ) : Bool × Index D → ℝ
  | (false,i) => B.u g i
  | (true,i) => B.v g i

theorem labels_cover (h : SignedRamp g) (p q : Bool × Index D) :
    dist w (B.point p) (B.point q) ≤ B.label g p + B.label g q := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  cases i <;> cases j
  · exact B.separated_L h x y
  · exact B.separated_LR h x y
  · rw [dist_comm,add_comm];exact B.separated_LR h y x
  exact B.separated_R h x y

theorem gain {u : Index D → ℝ} {b : ℝ} (diff : ∀ i, |g i-u i| ≤ b) (p : Bool × Index D) :
    B.label g p ≤ B.label u p + b := by
  obtain ⟨z,i⟩ := p
  have h := abs_le.mp (diff i)
  cases z <;> simp only [label,Band.u,v] <;> linarith

end Band

end
end PlanarHull
