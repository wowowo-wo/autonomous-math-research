import PlanarHull.Correspondence
import PlanarHull.LocalHull
import PlanarHull.Cells

/-! # Uniform covering bounds for hulls of balls near the grid -/


namespace PlanarHull
noncomputable section


namespace Compare
open Filter Topology

variable {A : Type*} {r : A → A → ℝ} {w : ℤ → ℕ} {H : ℝ}

theorem base_cells (m : Metric r) (j : Pt → A) (grid : ∀ p q, r (j p) (j q) = dist w p q)
    (near : ∀ a, ∃ p, r (j p) a ≤ H) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ p : Pt, ∃ color : ball r (j p) n → Fin K,
      ∀ x y, color x = color y → inside r (j p) n x y ≤ ε * n := by
  obtain ⟨K,c⟩ := cells w (ε/4) (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (max H (4*H/ε))
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  have big := hN.trans_le (Nat.cast_le (α := ℝ) |>.mpr hn)
  have hl := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt big)
  have hh := (le_max_left _ _).trans_lt big
  intro p
  obtain ⟨col,hcol⟩ := c p (2*n) (by omega)
  let f (x : ball r (j p) n) := (near x.val).choose
  have error (x : ball r (j p) n) : r (j (f x)) x.val ≤ H := (near x.val).choose_spec
  have rad (x : ball r (j p) n) : dist w (f x) p ≤ ↑(2*n : ℕ) := by
    rw [← grid,Nat.cast_mul,Nat.cast_ofNat]
    linarith [m.tri (j (f x)) x.val (j p),x.property,error x]
  refine ⟨fun x => col (f x),?_⟩
  intro x y eq
  have k := hcol (f x) (f y) (rad x) (rad y) eq
  rw [← grid,Nat.cast_mul,Nat.cast_ofNat] at k
  unfold inside
  linarith [m.tri x.val (j (f x)) y.val,m.tri (j (f x)) (j (f y)) y.val,
    m.sym (j (f x)) x.val,error x,error y]

theorem ball_entropy (m : Metric r) (j : Pt → A)
    (grid : ∀ p q, r (j p) (j q) = dist w p q) (near : ∀ a, ∃ p, r (j p) a ≤ H)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ p : Pt,
      ∃ c : LocalHull (inside r (j p) n) → (Fin K → Fin (L+1)),
        ∀ x y, c x = c y → localDist x y ≤ 3*ε*n := by
  obtain ⟨K,k⟩ := base_cells m j grid near ε he
  obtain ⟨L,c,fine⟩ := real_cells ε he
  refine ⟨K,L,?_⟩
  filter_upwards [k,eventually_gt_atTop 0] with n h hn
  intro p
  have := inhabited m (j p) n
  obtain ⟨color,small⟩ := h p
  exact local_entropy (metric m _ _) (Nat.cast_pos.mpr hn) (diameter m _ _)
    color small c fine

end Compare

end
end PlanarHull
