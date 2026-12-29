import PlanarHull.Realization

/-! # Large equilateral sets around a grid vertex

Use one ramp of height n on each of the n consecutive intervals of length n.
For two different ramps, the left endpoint of the later interval detects the
whole difference.
-/

namespace PlanarHull
noncomputable section

variable {n : ℕ} {w : ℤ → ℕ}

namespace Packing

def step (i : Fin n) (t : Index (n*n)) : ℝ :=
  (min n (t.val - n*i.val) : ℕ)

theorem valid (hn : 0 < n) (i : Fin n) : Ramp (step i) where
  nn _ := Nat.cast_nonneg _
  top t := Nat.cast_le.mpr ((min_le_left n _).trans (Nat.le_mul_of_pos_right n hn))
  mono := by
    intro s t h
    exact Nat.cast_le.mpr (min_le_min_left _ (Nat.sub_le_sub_right h _))
  rise := by
    intro s t h
    have bound : min n (t.val - n*i.val) + s.val ≤ min n (s.val - n*i.val) + t.val := by
      change s.val ≤ t.val at h
      simp only [min_def]
      split_ifs <;> omega
    have r := Nat.cast_le (α := ℝ) |>.mpr bound
    rw [Nat.cast_add, Nat.cast_add] at r
    unfold step
    linarith only [r]

theorem finish (i : Fin n) : step i (tip (n*n)) = n := by
  have h := Nat.mul_le_mul_left n i.isLt
  rw [Nat.mul_succ] at h
  unfold step tip
  dsimp only
  rw [min_eq_left (by omega)]

theorem detect {i j : Fin n} (h : i < j) :
    ∃ t, |step i t - step j t| = (n:ℝ) := by
  have width := Nat.mul_le_mul_left n (show i.val + 1 ≤ j.val from h)
  rw [Nat.mul_succ] at width
  refine ⟨⟨n*j.val, Nat.lt_succ_of_le (Nat.mul_le_mul_left n j.isLt.le)⟩, ?_⟩
  dsimp only [step]
  rw [min_eq_left (by omega), Nat.sub_self, min_eq_right (Nat.zero_le _), Nat.cast_zero,
    sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]

theorem discrete (n : ℕ) :
    Metric (fun i j : Fin n => if i = j then 0 else (n:ℝ)) where
  diag i := by simp
  sym i j := by simp [eq_comm]
  tri i j k := by
    by_cases h : i = j
    · simp [h]
    rw [ite_eq_right h]
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A continuum of choices of a ramp at every scale. -/
abbrev Parameter := {x : ℝ // 0 ≤ x ∧ x < 1}

def index (a : Parameter) (n : ℕ) : Fin (n+1) :=
  ⟨⌊((n+1:ℕ):ℝ)*a.val⌋₊,
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) a.property.1)).mpr
      (mul_lt_of_lt_one_right (by positivity) a.property.2)⟩

private theorem apart {a b : Parameter} (h : a.val < b.val) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → index a n ≠ index b n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (b.val - a.val))
  refine ⟨N,?_⟩
  intro n hn eq
  let K := ((n+1:ℕ):ℝ)
  have lt : 1 < K * (b.val - a.val) :=
    (div_lt_iff₀ (sub_pos.mpr h)).mp
      (hN.trans_le (Nat.cast_le.mpr (show N ≤ n+1 by omega)))
  have same : ⌊K*a.val⌋₊ = ⌊K*b.val⌋₊ := congrArg Fin.val eq
  have upper := Nat.lt_floor_add_one (K*b.val)
  rw [← same] at upper
  have lower := Nat.floor_le (mul_nonneg (show 0 ≤ K by unfold K; positivity) a.property.1)
  linarith only [lt,upper,lower]

theorem distinct {a b : Parameter} (h : a ≠ b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → index a n ≠ index b n := by
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun he => h (Subtype.ext he)) with lt|gt
  · exact apart lt
  obtain ⟨N,k⟩ := apart gt
  exact ⟨N,fun n hn => (k n hn).symm⟩

end Packing

/-- A band of width n² supplies n extremal functions, at distance n from
one another and at distance n from the central grid vertex. -/
theorem Band.packing (B : Band w (n*n)) (hn : 0 < n) :
    ∃ F : Fin n → Pt → ℝ,
      Isometric w (fun i j : Fin n => if i = j then 0 else (n:ℝ)) F ∧
      ∀ i, F i (B.x (n*n)) = n := by
  obtain ⟨F,iso,_,_,base⟩ := B.realize (Packing.discrete n) Packing.step (Packing.valid hn)
    (by
      intro i j t
      split
      · next eq => simp [eq]
      apply abs_le.mpr
      have upper (a : Fin n) : Packing.step a t ≤ (n:ℝ) :=
        Nat.cast_le.mpr (min_le_left _ _)
      constructor <;> linarith [(Packing.valid hn i).nn t,(Packing.valid hn j).nn t,
        upper i,upper j])
    (by
      intro i j
      split
      · next eq => exact ⟨tip _,by simp [eq]⟩
      next ne =>
        rcases lt_or_gt_of_ne ne with lt|gt
        · exact Packing.detect lt
        obtain ⟨t,h⟩ := Packing.detect gt
        exact ⟨t, (abs_sub_comm ..).trans h⟩)
  exact ⟨F,iso,fun i => (base i).trans (Packing.finish i)⟩

end
end PlanarHull
