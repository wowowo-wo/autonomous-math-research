import Rips.Cost

namespace Rips
open Finset Classical
noncomputable section
variable {X : Type} [MetricSpace X] (P : Finset X) [Nonempty P]
  (L : ℕ) (R : ℝ) (a : P → ℕ)

def winner (x : X) : P :=
  (exists_max_image univ (score (bias P L R x) a) univ_nonempty).choose

theorem wins (x : X) (y : P) :
    score (bias P L R x) a y ≤ score (bias P L R x) a (winner P L R a x) :=
  (exists_max_image univ (score (bias P L R x) a) univ_nonempty).choose_spec.2 y (mem_univ _)

def assign (x : X) : X := winner P L R a x

theorem assign_near (hR : 0 < R) (z : X) (r : ℝ) {x : X} (hx : dist x z ≤ 2*r) :
    winner P L R a x ∈ near (score (bias P L R z) a) (width L R r) := by
  refine mem_filter.mpr ⟨mem_univ _,fun y => ?_⟩
  have e := wins P L R a x y
  have f := bias_le P L hR hx (winner P L R a x)
  have g := bias_le P L hR (show dist z x ≤ 2*r by rwa [dist_comm]) y
  unfold score at e ⊢
  unfold width
  omega

theorem assign_card (hR : 0 < R) (z : X) (r : ℝ) (U : Finset X)
    (hu : ∀ x ∈ U, dist x z ≤ 2*r) :
    ((U ∩ P).image (assign P L R a)).card ≤
      (near (score (bias P L R z) a) (width L R r)).card := by
  apply le_trans _ (card_image_le (f := fun y : P => (y:X)))
  refine card_le_card ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,assign_near P L R a hR z r (hu _ (mem_inter.mp hx).1),rfl⟩

theorem box_lt {Y : Type} [Fintype Y] {m : ℕ} {b : Y → ℕ} (hb : b ∈ box Y m) (y : Y) : b y < m :=
  mem_range.mp (Fintype.mem_piFinset.mp hb y)

theorem assign_dist (hl : 1 ≤ L) (hR : 0 < R) (Q : ℕ) (ha : a ∈ box P (4096*L*Q))
    (x : X) (hx : x ∈ P) :
    assign P L R a x ∈ P ∧ dist x (assign P L R a x) ≤ 4096*Q*R := by
  let y := winner P L R a x
  refine ⟨y.property,?_⟩
  have h := wins P L R a x ⟨x,hx⟩
  change score _ _ _ ≤ score _ _ y at h
  simp only [score,bias,dist_self,zero_mul,zero_div,Nat.floor_zero] at h
  have b : a y < 4096*L*Q := box_lt ha y
  have e : ⌊dist x (y:X)*L/R⌋₊ + 1 ≤ 4096*L*Q := by omega
  have hp : 0 < (L:ℝ) := by exact_mod_cast hl
  have hh : dist x (y:X)*L/R ≤ 4096*L*Q := by
    apply (Nat.lt_floor_add_one _).le.trans
    exact_mod_cast e
  apply le_of_mul_le_mul_right _ hp
  apply ((div_le_iff₀ hR).mp hh).trans
  exact le_of_eq (by ring)

end
end Rips
