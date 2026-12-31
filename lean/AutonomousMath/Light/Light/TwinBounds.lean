import Light.TwinEdges

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

theorem mir_step (a : Pattern) {i k : ℕ} (hi : i ≤ a.w) (hk : k < 2*a.n) :
    dist (mirror a i k) (mirror a i (k+1)) ≤ 1 := by
  by_cases h : k < a.n
  · rw [mirror,mirror,min_eq_left (by omega),min_eq_left (by omega)]
    exact a.step _ hi _ h
  rw [mirror,mirror,min_eq_right (by omega),min_eq_right (by omega),dist_comm,
    show 2*a.n-k = 2*a.n-(k+1)+1 by omega]
  exact a.step _ hi _ (by omega)

def Sound (p : Plan) (j : ℕ) (x y : V) :=
  (∀ k, j < k → x k = 0 ∧ y k = 0) ∧ ∀ k, dist (x k) (y k) ≤ d p j

theorem place_sound (h : Sound p j x y) {a b : ℕ} {s t : ℝ}
    (hab : b = a ∨ b = a+1) (hst : dist s t ≤ 1) :
    Sound p (j+1) (place p j x y a s) (place p j x y b t) := by
  constructor
  · intro k hk
    obtain ⟨u,v⟩ := h.1 k (by omega)
    simp [place, show k ≠ j+1 by omega,u,v]
  intro k
  unfold place
  by_cases ek : k = j+1
  · rw [ite_eq_left ek,ite_eq_left ek,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos (dp p (j+1))]
    rw [Real.dist_eq] at hst
    exact mul_le_of_le_one_left (dp p (j+1)).le hst
  rw [ite_eq_right ek,ite_eq_right ek,dist_add_left]
  rcases hab with rfl|rfl
  · rw [dist_self]; exact (dp p _).le
  rw [Real.dist_eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
    sub_add_cancel_left,abs_neg,abs_div,abs_of_pos (show (0:ℝ) < 2 * (p j).n by have := (p j).pos;positivity),
    ← Real.dist_eq,dist_comm,d]
  exact div_le_div_of_nonneg_right (h.2 k) (by positivity)

theorem E.sound (e : E p j x y) : Sound p j x y := by
  induction j generalizing x y with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y) = (src,dst) from mem_singleton_iff.mp e)
    constructor
    · intro k hk; simp [src,dst,hk.ne']
    intro k
    unfold src dst
    split <;> norm_num [Real.dist_eq,d]
  | succ j ih =>
    obtain ⟨a,b,h,⟨i,hi,k,hk,g⟩|⟨k,hk,g⟩⟩ := children e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact place_sound (ih h) (.inr rfl) (mir_step _ hi hk)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    exact place_sound (ih h) (.inl rfl) (by simp)

theorem E.left (e : E p j x y) (i : ℕ) : branch p j x y i 0 = x := by
  funext k
  by_cases h : k = j+1
  · simp [branch,place,h,mirror,(p j).start, (e.sound.1 (j+1) (by omega)).1]
  simp [branch,place,h]

theorem E.right (e : E p j x y) (i : ℕ) :
    branch p j x y i (2*(p j).n) = y := by
  funext k
  by_cases h : k = j+1
  · simp [branch,place,h,mirror,(p j).start, (e.sound.1 (j+1) (by omega)).2]
  have := (p j).pos
  simp [branch,place,h,mul_div_cancel₀ _ (show (2:ℝ)*(p j).n ≠ 0 by positivity)]

end
end Light.Twin
