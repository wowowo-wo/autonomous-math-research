import Light.SlitCollapse

namespace Light.Slit
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {ρ L C : ℝ} {n : ℕ}

theorem mark_chain (hp : 0 < ρ) (hl : 0 < L) (c : 0 < C) (fine : 5*C ≤ n)
    (m : ℕ → Y) (steps : ∀ i < n, dist (m i) (m (i+1)) ≤
      gauge ρ 0 ((mark ρ L n (i+1)).2 - (mark ρ L n i).2)) :
    Chain (m '' Set.Iic n) ((1/10*ρ)*L/(2*C)) (m 0) (m n) := by
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have short : ρ*L/4/(n:ℝ) ≤ (1/10*ρ)*L/(2*C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right fine (mul_pos hp hl).le]
  refine ⟨⟨0, Nat.zero_le _,rfl⟩,?_⟩
  suffices ∀ k ≤ n, Relation.ReflTransGen (fun x y : Y =>
      dist x y ≤ 1/10*ρ*L/(2*C) ∧ y ∈ m '' Set.Iic n) (m 0) (m k) from this n le_rfl
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ i ih =>
    intro hi
    exact (ih (Nat.le_of_succ_le hi)).tail
      ⟨(steps i hi).trans ((mark_step hp hl hn i).trans short),⟨_,hi,rfl⟩⟩

variable (D : Inserted ρ L X)

/-- A slit in an earlier round is read in the final metric Y.
Later changes require only a collapse and the transverse path.
No separation or chain hypothesis occurs here. -/
theorem Inserted.layer (hp : 0 < ρ) (hr : ρ ≤ 1) (hl : 0 < L)
    (c : 0 < C) (fine : 5*C ≤ n) {P : Y → Y → ℝ → Prop} {a b : Y}
    (f : Y → X) (proj : LipschitzWith 1 f)
    (m : ℕ → Y) (matchmark : ∀ i ≤ n, f (m i) = D.ι (mark ρ L n i))
    (steps : ∀ i < n, dist (m i) (m (i+1)) ≤
      gauge ρ 0 ((mark ρ L n (i+1)).2 - (mark ρ L n i).2))
    (children : ∀ i ≤ n, P a (m i) (L/2) ∧ P (m i) b (L/2)) :
    Layer (1/10*ρ) C P a b L L := by
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  refine .slit hl (mark_chain hp hl c fine m steps) ?_ ?_
  · have lo := D.extreme hp hr hl hn
    rw [← matchmark _ (Nat.zero_le _),← matchmark _ le_rfl] at lo
    rw [show 1/10*ρ*L = ρ*L/10 by ring]
    exact lo.trans (proj.dist_le_mul _ _ |>.trans_eq (by simp))
  · rintro _ ⟨i,hi,rfl⟩
    exact children _ hi

/-- For the last round, the whole layer follows from the intrinsic
gluing model. There is no retained-path or tip-distance assumption. -/
theorem Inserted.one_round (hp : 0 < ρ) (hr : ρ ≤ 1) (hl : 0 < L)
    (c : 0 < C) (fine : 5*C ≤ n) {r : ℝ} (h : r ≤ 1) :
    Rounds (1/10*ρ) C r 1 (D.ι (0,0)) (D.ι (L,0)) L := by
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  refine ⟨L,mul_le_of_le_one_left hl.le h,?_⟩
  refine D.layer hp hr hl c fine id (LipschitzWith.id)
    (fun i => D.ι (mark ρ L n i)) (fun _ _ => rfl) ?_ ?_
  · intro i hi
    simpa only [mark, sub_self] using
      D.chord _ _ (mark_inside hp hl hn hi.le) (mark_inside hp hl hn hi)
  · intro i hi
    obtain ⟨left,right⟩ := D.halves hp hl hn hi
    exact ⟨⟨half_pos hl,left⟩,⟨half_pos hl,right⟩⟩

end Light.Slit
