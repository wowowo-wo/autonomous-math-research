import PlanarHull.Basic

/-! # Shortest walks and integer potentials -/

namespace PlanarHull

theorem rise {x y : ℤ} {P : ℤ → Prop} (le : x ≤ y) (start : P x)
    (step : ∀ t, x ≤ t → t < y → P t → P (t+1)) : P y := by
  have all (k : ℕ) (hk : x+k ≤ y) : P (x+k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [show x + (↑(k+1) : ℤ) = x + k + 1 by omega]
      exact step _ (by omega) (by omega) (ih (by omega))
  have eq : x + (↑(y-x).toNat : ℤ) = y := by omega
  exact eq ▸ all (y-x).toNat eq.le

variable {w : ℤ → ℕ} {p q : Pt} {k : ℕ}

theorem horizontal (w : ℤ → ℕ) (x z y : ℤ) : Walk w (x,y) (z,y) (x-z).natAbs := by
  have east (l r : ℤ) (h : l ≤ r) : Walk w (l,y) (r,y) (l-r).natAbs := by
    apply rise (P := fun t => Walk w (l,y) (t,y) (l-t).natAbs) h
    · simpa using Walk.nil (w := w) (l,y)
    intro t lt _ ih
    rw [show (l-(t+1)).natAbs = (l-t).natAbs + 1 by omega]
    exact ih.join (.east t y)
  rcases le_total x z with a|a
  · exact east _ _ a
  rw [show (x-z).natAbs = (z-x).natAbs by omega]
  exact (east _ _ a).rev

private theorem connected (w : ℤ → ℕ) (p q : Pt) : ∃ k, Walk w p q k := by
  have up (x y z : ℤ) (h : y ≤ z) : ∃ k, Walk w (x,y) (x,z) k := by
    apply rise (P := fun t => ∃ k, Walk w (x,y) (x,t) k) h
    · exact ⟨_, .nil _⟩
    rintro t _ _ ⟨_, r⟩
    exact ⟨_, r.join (.north x t)⟩
  obtain ⟨x,y⟩ := p
  obtain ⟨z,u⟩ := q
  have r := horizontal w x z y
  rcases le_total y u with h|h
  · obtain ⟨_,s⟩ := up z y u h
    exact ⟨_, r.join s⟩
  obtain ⟨_,s⟩ := up z u y h
  exact ⟨_, r.join s.rev⟩

theorem shortest (w : ℤ → ℕ) (p q : Pt) : Walk w p q (steps w p q) :=
  Nat.sInf_mem (s := {k | Walk w p q k}) (connected w p q)

theorem Walk.upper (r : Walk w p q k) : steps w p q ≤ k :=
  Nat.sInf_le (s := {n | Walk w p q n}) r

theorem steps_comm (w : ℤ → ℕ) (p q : Pt) : steps w p q = steps w q p :=
  le_antisymm (shortest w q p).rev.upper (shortest w p q).rev.upper

theorem steps_triangle (w : ℤ → ℕ) (p q r : Pt) :
    steps w p r ≤ steps w p q + steps w q r :=
  ((shortest w p q).join (shortest w q r)).upper

theorem Walk.man_le (r : Walk w p q k) : man p q ≤ k := by
  induction r with
  | nil p => simp [man]
  | east x y => simp [man]
  | north x y => simp [man, toll]; split <;> omega
  | rev _ ih => unfold man at *; omega
  | join _ _ ih jh => unfold man at *; omega

theorem dist_comm (w : ℤ → ℕ) (p q : Pt) : dist w p q = dist w q p := by
  unfold dist
  rw [steps_comm]

theorem dist_self (w : ℤ → ℕ) (p : Pt) : dist w p p = 0 := by
  unfold dist
  rw [Nat.eq_zero_of_le_zero (Walk.nil (w := w) p).upper, Nat.cast_zero]

theorem dist_triangle (w : ℤ → ℕ) (p q r : Pt) : dist w p r ≤ dist w p q + dist w q r := by
  unfold dist
  exact_mod_cast steps_triangle w p q r

theorem dist_ge (w : ℤ → ℕ) (p q : Pt) : (man p q : ℝ) ≤ dist w p q :=
  Nat.cast_le.mpr (shortest w p q).man_le

theorem grid_positive (w : ℤ → ℕ) {p q : Pt} (ne : p ≠ q) : 0 < dist w p q := by
  have pos : 0 < man p q := by
    unfold man
    by_contra! h
    exact ne (Prod.ext (by omega) (by omega))
  exact (Nat.cast_pos.mpr pos).trans_le (dist_ge w p q)

theorem dist_zero_iff (w : ℤ → ℕ) (p q : Pt) : dist w p q = 0 ↔ p = q := by
  constructor
  · intro h
    by_contra ne
    exact (grid_positive w ne).ne h.symm
  rintro rfl
  exact dist_self _ _

/-- An integer function with bounded changes on steps gives a lower bound
for each path length. -/
theorem potential (w : ℤ → ℕ) (F : Pt → ℤ)
    (east : ∀ x y : ℤ, (F (x+1,y) - F (x,y)).natAbs ≤ 1)
    (north : ∀ x y : ℤ, (F (x,y+1) - F (x,y)).natAbs ≤ toll w x y)
    (p q : Pt) : F q - F p ≤ (steps w p q : ℤ) := by
  have bound {u v n} (r : Walk w u v n) : (F v - F u).natAbs ≤ n := by
    induction r with
    | nil p => simp
    | east x y => exact east x y
    | north x y => exact north x y
    | rev _ ih => omega
    | join _ _ ih jh => omega
  have := bound (shortest w p q)
  omega

theorem vertical {x l u : ℤ} (h : l ≤ u) (F : ℤ → ℤ)
    (inc : ∀ t, l ≤ t → t < u → (toll w x t : ℤ) ≤ F (t+1) - F t) :
    (steps w (x,l) (x,u) : ℤ) ≤ F u - F l := by
  apply rise (P := fun t => (steps w (x,l) (x,t) : ℤ) ≤ F t - F l) h
  · have hh := (Walk.nil (w := w) (x,l)).upper
    omega
  intro t ht tu ih
  have st := steps_triangle w (x,l) (x,t) (x,t+1)
  have north := (Walk.north (w := w) x t).upper
  have := inc _ ht tu
  omega

end PlanarHull
