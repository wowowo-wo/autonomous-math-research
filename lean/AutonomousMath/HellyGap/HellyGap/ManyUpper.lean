import HellyGap.ManyMetric

/-! # Upper bounds in the many-ball example

First intersect the coordinate boxes. Use the greatest permitted time
and the least space coordinates. The budget can be met by moving this
point a little further in the same directions.
-/

namespace HellyGap.Many

variable {k a b s : ℕ} {I : Type}

private structure Box (x : I → Vertex k) (r : I → ℕ) where
  U : ℕ
  v : Fin (N k) → ℕ
  top : U < T k → ∃ j, U = (x j).t + r j
  low : ∀ i, ∃ j, v i = (x j).x i - r j
  time : ∀ j, (x j).t ≤ U + r j
  time' : ∀ j, U ≤ (x j).t + r j
  space : ∀ j i, (x j).x i ≤ v i + r j
  space' : ∀ j i, v i ≤ (x j).x i + r j

variable {x : I → Vertex k} {r : I → ℕ}

private theorem box_exists (hk : 2 ≤ k) (i₀ : I)
    (h : ∀ i j, (graph k).dist (x i) (x j) ≤ r i + r j) : Nonempty (Box x r) := by
  classical
  have ex : ∃ u, ∃ j, u = (x j).t + r j := ⟨_, i₀, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec ex
  let P (i : Fin (N k)) (z : ℕ) := ∃ j, z = (x j).x i - r j
  let v (i : Fin (N k)) := Nat.findGreatest (P i) (X k)
  have ok (j : I) (i : Fin (N k)) : (x j).x i - r j ≤ X k :=
    (Nat.sub_le _ _).trans ((x j).space i)
  have hv (i : Fin (N k)) : P i (v i) :=
    Nat.findGreatest_spec (P := P i) (ok i₀ i) ⟨i₀,rfl⟩
  refine ⟨min (T k) (Nat.find ex), v, ?_, hv, ?_, ?_, ?_, ?_⟩
  · intro hU
    exact ⟨p, by omega⟩
  · intro j
    have := (near_of_dist hk (h j p)).time
    have := (x j).time
    omega
  · intro j
    exact (min_le_right _ _).trans (Nat.find_min' ex ⟨j, rfl⟩)
  · intro j i
    exact Nat.sub_le_iff_le_add.mp
      (Nat.le_findGreatest (P := P i) (ok j i) ⟨j,rfl⟩)
  · intro j i
    obtain ⟨q,hq⟩ := hv i
    have := (near_of_dist hk (h q j)).space i
    omega

private theorem Box.solve (B : Box x r) (hk : 2 ≤ k)
    (budget : B.U+s < T k → ∑ i, φ k (B.v i) ≤ 2^s * A k (B.U+s)) :
    ∃ y, ∀ j, (graph k).dist (x j) y ≤ r j + (s+1) := by
  have space (i : Fin (N k)) : B.v i - s ≤ X k := by
    obtain ⟨j,hj⟩ := B.low i
    have := (x j).space i
    omega
  have valid : ∑ i, φ k (B.v i - s) ≤ A k (min (T k) (B.U+s)) := by
    rcases lt_or_ge (B.U+s) (T k) with sub | cap
    · rw [min_eq_right sub.le]
      apply Nat.le_of_mul_le_mul_left _ (pow_pos s)
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum (fun _ _ => φ_sub _ _ _)).trans (budget sub)
    · rw [min_eq_left cap]
      exact full_budget space
  let y : Vertex k := ⟨_, _, min_le_left _ _, space, valid⟩
  refine ⟨y, fun j => ?_⟩
  rw [← Nat.add_assoc]
  apply dist_le hk
  have := (x j).time
  have := B.time j
  have := B.time' j
  constructor
  · dsimp [y]; omega
  · dsimp [y]; omega
  · intro i
    have := B.space j i
    dsimp [y]
    omega
  · intro i
    have := B.space' j i
    dsimp [y]
    omega

/-- It is enough to pay for a finite list of balls that attain all the
space-coordinate extrema, even if the family itself is infinite. -/
private theorem finite_charges (hk : 2 ≤ k) {J : Type} [Fintype J]
    (hm : Fintype.card J ≤ 4^s) (h : ∀ i j, (graph k).dist (x i) (x j) ≤ r i + r j)
    (active : ∀ B : Box x r, ∃ f : J → I, ∀ i, ∃ j, B.v i = (x (f j)).x i - r (f j)) :
    ∃ y, ∀ i, (graph k).dist (x i) y ≤ r i + (s+1) := by
  by_cases hi : Nonempty I
  · obtain ⟨i₀⟩ := hi
    by_cases small : ∃ j, r j ≤ s
    · obtain ⟨j,hj⟩ := small
      exact ⟨x j, fun i => (h i j).trans (by omega)⟩
    obtain ⟨B⟩ := box_exists hk i₀ h
    apply B.solve hk
    intro _
    have one (j : I) : 2^s * (∑ i, φ k ((x j).x i - r j)) ≤ A k (B.U+s) := by
      have hr : ¬r j ≤ s := fun hj => small ⟨j,hj⟩
      have := B.time j
      exact discounted hk _ (by omega) (by omega)
    obtain ⟨f,hf⟩ := active B
    have combined : ∑ i, φ k (B.v i) ≤ ∑ j, ∑ i, φ k ((x (f j)).x i - r (f j)) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨j,hj⟩ := hf i
      rw [hj]
      exact Finset.single_le_sum (f := fun j => φ k ((x (f j)).x i - r (f j)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos s)
    calc
      _ ≤ 2^s * (∑ j, ∑ i, φ k ((x (f j)).x i - r (f j))) := Nat.mul_le_mul_left _ combined
      _ ≤ ∑ _ : J, A k (B.U+s) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => one (f j)
      _ = Fintype.card J * A k (B.U+s) := by simp
      _ ≤ 4^s * A k (B.U+s) := Nat.mul_le_mul_right _ hm
      _ = _ := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.two_mul, Nat.pow_mul]
  · exact ⟨bottom k, fun i => (hi ⟨i⟩).elim⟩

/-- With at most `4^s` balls the error is at most `s+1`. Taking the
least such `s` gives the rounded half-logarithm in the theorem. -/
theorem few (hk : 2 ≤ k) {I : Type} [Fintype I] {s : ℕ}
    (hm : Fintype.card I ≤ 4^s) (x : I → Vertex k) (r : I → ℕ)
    (h : ∀ i j, (graph k).dist (x i) (x j) ≤ r i + r j) :
    ∃ y, ∀ i, (graph k).dist (x i) y ≤ r i + (s+1) := by
  exact finite_charges hk hm h (fun B => ⟨id, B.low⟩)

/-- At most `N` balls are needed to attain all space-coordinate extrema. -/
theorem all_radii (hk : 2 ≤ k) (hm : N k ≤ 4^s) : AllRadii (graph k) (s+1) := by
  intro I x r h
  apply finite_charges hk (J := Fin (N k)) (by simpa using hm) h
  intro B
  choose f hf using B.low
  exact ⟨f, fun i => ⟨i,hf i⟩⟩

/-- If the ball realizing the time bound has small radius, charge all
coordinates to that ball. -/
private theorem Box.charge_one (B : Box x r) (hk : 2 ≤ k)
    (cap : B.U+1 < T k) (j : I) (eq : B.U = (x j).t + r j)
    (small : r j < T k - B.U) :
    ∑ i, φ k (B.v i) ≤ 2 * A k (B.U+1) := by
  have base : L k ≤ A k (x j).t := (A_zero k).trans (A_mono hk (Nat.zero_le _))
  have ratio : M k (x j).t ≤ 2 * M k (B.U+1) := by unfold M; omega
  calc
    _ ≤ ∑ i, 2^(r j) * (φ k ((x j).x i) + k) :=
      Finset.sum_le_sum fun i _ => (φ_mono k (B.space' j i)).trans (φ_add _ _ _)
    _ = 2^(r j) * ((∑ i, φ k ((x j).x i)) + L k) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp [L, Nat.mul_comm]
    _ ≤ 2^(r j) * (2 * A k (x j).t) := by
      apply Nat.mul_le_mul_left
      have := (x j).budget
      omega
    _ = 2 * (2^B.U * M k (x j).t) := by
      rw [Nat.mul_left_comm, A, ← Nat.mul_assoc (2^(r j)), ← Nat.pow_add,
        Nat.add_comm (r j), ← eq]
    _ ≤ 2 * A k (B.U+1) := by
      rw [A, Nat.pow_succ, Nat.mul_assoc (2^B.U)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ratio)

/-- When all ordinary radii are large, the ordinary coordinates are
bounded by a common baseline. Only one ball needs a separate charge. -/
private theorem Box.charge_rest (B : Box x r) (hk : 2 ≤ k) (z : I)
    (large : ∀ j, j ≠ z → T k - B.U ≤ r j) :
    ∑ i, φ k (B.v i) ≤ 2 * A k (B.U+1) := by
  have one : ∑ i, φ k ((x z).x i - r z) ≤ A k B.U := by
    simpa using discounted hk (x z) (Nat.zero_le (r z)) (u := B.U) (by
      have := B.time z
      omega)
  have rest : N k * φ k (B.U-k) ≤ A k B.U := by
    apply (baseline k B.U).trans
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by unfold M; omega)
  calc
    _ ≤ ∑ i, (φ k ((x z).x i - r z) + φ k (B.U-k)) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨j,hj⟩ := B.low i
      by_cases hz : j = z
      · rw [hj, hz]; exact Nat.le_add_right _ _
      · have := large j hz
        have := (x j).space i
        have : X k + k = T k := by unfold X T; omega
        apply (φ_mono k (show B.v i ≤ B.U-k by omega)).trans
        exact Nat.le_add_left _ _
    _ = (∑ i, φ k ((x z).x i - r z)) + N k * φ k (B.U-k) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ 2 * A k (B.U+1) := by
      rw [Nat.two_mul]
      exact (Nat.add_le_add one rest).trans (Nat.add_le_add
        (A_mono hk (Nat.le_succ B.U)) (A_mono hk (Nat.le_succ B.U)))

private theorem at_most_one (hk : 2 ≤ k) (z : I) (upper : ∀ j, r j ≤ b)
    (ordinary : ∀ j, j ≠ z → r j = b)
    (h : ∀ i j, (graph k).dist (x i) (x j) ≤ r i + r j) :
    ∃ y, ∀ i, (graph k).dist (x i) y ≤ r i + 2 := by
  obtain ⟨B⟩ := box_exists hk z h
  apply B.solve (s := 1) hk
  intro cap
  obtain ⟨j,hj⟩ := B.top (by omega)
  rcases lt_or_ge (r j) (T k - B.U) with small | large
  · exact B.charge_one hk cap j hj small
  · exact B.charge_rest hk z fun i hi => by rw [ordinary i hi]; exact large.trans (upper j)

/-- All but one of the radii equal the maximum. There is no restriction
on the cardinality of the index set. -/
theorem smaller (hk : 2 ≤ k) {a b : ℕ} (hab : a ≤ b) :
    ExceptionalAt (graph k) a b 2 := by
  intro I x z hxx hxz
  let p : Option I → Vertex k := fun i => Option.elim i z x
  let r : Option I → ℕ := fun i => Option.elim i a (fun _ => b)
  have upper : ∀ j, r j ≤ b := by rintro (_|_); exact hab; exact le_rfl
  have ordinary : ∀ j, j ≠ none → r j = b := by
    rintro (_|_) ne
    · exact (ne rfl).elim
    · rfl
  have h : ∀ i j, (graph k).dist (p i) (p j) ≤ r i + r j := by
    rintro (_|i) (_|j)
    · simp
    · rw [SimpleGraph.dist_comm, Nat.add_comm]; exact hxz j
    · exact hxz i
    · exact hxx i j
  obtain ⟨y,hy⟩ := at_most_one hk none upper ordinary h
  exact ⟨y, fun i => hy (some i), hy none⟩

theorem equal (hk : 2 ≤ k) : EqualRadius (graph k) 2 := by
  intro I x b h
  by_cases hi : Nonempty I
  · obtain ⟨i⟩ := hi
    obtain ⟨y,hy,_⟩ := smaller hk (le_refl b) x (x i) h (fun j => h j i)
    exact ⟨y,hy⟩
  · exact ⟨bottom k, fun i => (hi ⟨i⟩).elim⟩

end HellyGap.Many
