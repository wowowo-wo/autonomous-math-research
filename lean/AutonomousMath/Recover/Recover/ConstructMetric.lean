import Recover.ConstructTable

/-! # Triangle inequalities for the grid and the blocks -/

namespace Recover.Grid
open Point Body

variable {h f p : ℕ}

private theorem base_symm (x y : Point h) : base x y = base y x := by
  cases x <;> cases y <;> simp [base, eq_comm]

private theorem base_bounds (x y : Point h) :
    base x y ≤ 4 ∧ (base x y = 0 ↔ x = y) := by
  cases x <;> cases y <;> simp [base] <;> split_ifs <;> simp_all

private theorem base_triangle (x z y : Point h) : base x y ≤ base x z + base z y := by
  cases x <;> cases y <;> cases z <;> simp [base] <;> split_ifs <;> first | omega | grind

private theorem within_symm (a b : Body p) : within a b = within b a := by
  cases a <;> cases b <;> simp [within, eq_comm]

private theorem radius_bound (a : Body p) : 1 ≤ radius a ∧ radius a ≤ 3 := by
  cases a <;> simp [radius]

private theorem within_bounds (a b : Body p) :
    within a b ≤ radius a + radius b ∧ radius a ≤ within a b + radius b ∧
    (within a b = 0 ↔ a = b) := by
  cases a <;> cases b <;> simp [within, radius] <;> split_ifs <;> simp_all

private theorem within_triangle (a c b : Body p) : within a b ≤ within a c + within c b := by
  cases a <;> cases b <;> cases c <;> simp [within] <;> split_ifs <;> omega

private theorem blocks_symm (a b : Fin f × Body p) : blocks a b = blocks b a := by
  unfold blocks
  rw [within_symm, add_comm]
  simp only [eq_comm]

private theorem blocks_bounds (a b : Fin f × Body p) :
    blocks a b ≤ 6 ∧ (blocks a b = 0 ↔ a = b) := by
  have := within_bounds a.2 b.2
  have := radius_bound a.2
  have := radius_bound b.2
  unfold blocks
  rw [Prod.ext_iff]
  split_ifs with he
  · exact ⟨by omega, by simp [he, (within_bounds a.2 b.2).2.2]⟩
  · exact ⟨by omega, by simp [he]; omega⟩

private theorem blocks_triangle (a c b : Fin f × Body p) :
    blocks a b ≤ blocks a c + blocks c b := by
  have := within_triangle a.2 c.2 b.2
  have := within_bounds a.2 b.2
  have := within_bounds a.2 c.2
  have hb := within_bounds b.2 c.2
  rw [within_symm] at hb
  unfold blocks
  split_ifs <;> omega

private theorem spoke_bounds (u : Secret h f p) (x : Point h) (a : Fin f × Body p) :
    radius a.2 ≤ spoke u x a ∧ spoke u x a ≤ 5 ∧
    spoke u x a ≤ base x center + radius a.2 ∧
    base x center ≤ spoke u x a + radius a.2 := by
  obtain ⟨b,t⟩ := a
  cases x <;> cases t <;> simp [spoke, link, base, radius] <;> split_ifs <;> omega

private theorem two_points (u : Secret h f p) (x y : Point h) (a : Fin f × Body p) :
    base x y ≤ spoke u x a + spoke u y a ∧
    spoke u x a ≤ base x y + spoke u y a := by
  obtain ⟨b,t⟩ := a
  cases x <;> cases y <;> cases t <;> simp [base, spoke, link, radius] <;>
    split_ifs <;> first | omega | grind

private theorem one_block (u : Secret h f p) (x : Point h) (i : Fin f) (a b : Body p) :
    within a b ≤ spoke u x (i,a) + spoke u x (i,b) ∧
    spoke u x (i,a) ≤ within a b + spoke u x (i,b) := by
  have := within_bounds a b
  cases x with
  | cell w =>
    cases a <;> cases b <;> simp [spoke, link, within] <;> split_ifs <;> omega
  | _ => simp only [spoke]; omega

private theorem two_bodies (u : Secret h f p) (x : Point h) (a b : Fin f × Body p) :
    blocks a b ≤ spoke u x a + spoke u x b ∧
    spoke u x a ≤ blocks a b + spoke u x b := by
  unfold blocks
  split_ifs with same
  · obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    change i = j at same
    subst j
    exact one_block u x i a b
  · have := spoke_bounds u x a
    have := spoke_bounds u x b
    omega

private theorem raw_bounds (u : Secret h f p) (x y : Label h f p) :
    raw u x y ≤ 6 ∧ (raw u x y = 0 ↔ x = y) := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have b := base_bounds x y
      exact ⟨b.1.trans (by decide), by simpa only [raw, Sum.inl.injEq] using b.2⟩
    | inr a =>
      have := spoke_bounds u x a
      have := radius_bound a.2
      simp [raw]
      omega
  | inr a =>
    cases y with
    | inl y =>
      have := spoke_bounds u y a
      have := radius_bound a.2
      simp [raw]
      omega
    | inr b => simpa only [raw, Sum.inr.injEq] using blocks_bounds a b

private theorem raw_triangle (u : Secret h f p) (x z y : Label h f p) :
    raw u x y ≤ raw u x z + raw u z y := by
  cases x <;> cases z <;> cases y <;> simp only [raw]
  · exact base_triangle _ _ _
  · exact (two_points u _ _ _).2
  · exact (two_points u _ _ _).1
  · rw [add_comm, blocks_symm]
    exact (two_bodies u _ _ _).2
  · rw [add_comm, base_symm]
    exact (two_points u _ _ _).2
  · exact (two_bodies u _ _ _).1
  · exact (two_bodies u _ _ _).2
  · exact blocks_triangle _ _ _

theorem metric (u : Secret h f p) : Metric (d u) where
  diag x := by simp [d, (raw_bounds u x x).2.mpr rfl]
  symm x y := by
    cases x <;> cases y <;> simp [d, raw, base_symm, blocks_symm]
  pos {x y} hne := by
    have hpos := Nat.pos_of_ne_zero (mt (raw_bounds u x y).2.mp hne)
    unfold d
    exact_mod_cast hpos
  tri x z y := by
    unfold d
    exact_mod_cast raw_triangle u x z y

theorem diameter (u : Secret h f p) (x y : Label h f p) : d u x y ≤ 6 := by
  unfold d
  exact_mod_cast (raw_bounds u x y).1

theorem spectrum (u : Secret h f p) {x y : Label h f p} (hne : x ≠ y) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧ d u x y = k :=
  ⟨_, Nat.pos_of_ne_zero (mt (raw_bounds u x y).2.mp hne), (raw_bounds u x y).1, rfl⟩

/-- For a nonempty grid and at least one block, the normalization factor
depends only on the number of blocks. -/
theorem exact_diameter (hh : 1 ≤ h) (hf : 1 ≤ f) (u : Secret h f p) :
    (∀ x y, d u x y ≤ if 2 ≤ f then 6 else 5) ∧
    ∃ x y, d u x y = if 2 ≤ f then 6 else 5 := by
  by_cases two : 2 ≤ f
  · rw [ite_eq_left two]
    refine ⟨diameter u, .inr (⟨0,hf⟩, anchor), .inr (⟨1,two⟩, anchor), ?_⟩
    norm_num [d, raw, blocks, radius]
  · rw [ite_eq_right two]
    let x : Cell h := (⟨0, hh⟩, ⟨0, hh⟩)
    let b : Fin f := ⟨0, hf⟩
    refine ⟨?_, .inl (cell x), .inr (b,horiz (u (x,b))), ?_⟩
    · intro v w
      suffices raw u v w ≤ 5 by unfold d; exact_mod_cast this
      rcases v with v | ⟨i,a⟩ <;> rcases w with w | ⟨j,c⟩
      · exact (base_bounds v w).1.trans (by decide)
      · exact (spoke_bounds u v (j,c)).2.1
      · exact (spoke_bounds u w (i,a)).2.1
      · have hij : i = j := by omega
        cases a <;> cases c <;> simp [raw, blocks, hij, within] <;> split_ifs <;> omega
    · norm_num [d, raw, spoke, link]

end Recover.Grid
