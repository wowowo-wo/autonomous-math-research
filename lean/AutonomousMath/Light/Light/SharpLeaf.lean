import Light.SharpTree

namespace Light.Sharp
open Set

theorem base_mem (m : ℕ) (a x : ℝ) (h : x ∈ Icc (a-2^m) (a+2^m)) :
    (x,(1:ℝ)) ∈ tree m a := by
  induction m generalizing a with
  | zero =>
    rw [tree]
    exact ⟨x,by simpa using h,rfl⟩
  | succ m ih =>
    rw [tree]
    rw [pow_succ] at h
    rcases le_total x a with hx | hx
    · exact Or.inl (Or.inr (ih _ ⟨by linarith [h.1],by linarith⟩))
    exact Or.inr (ih _ ⟨by linarith, by linarith [h.2]⟩)

noncomputable def leaf (m : ℕ) (a : ℝ) (i : ℕ) := a-2^m + 2*i + 1

theorem leaf_route (m : ℕ) (a : ℝ) (i : ℕ) (hi : i < 2^m) :
    Route (tree m a) (a,2^m) (leaf m a i,1) (2^m-1) := by
  induction m generalizing a i with
  | zero =>
    have hi' : i = 0 := by simpa using hi
    subst i
    obtain ⟨_,h⟩ := route_root 0 a (a,1) (base_mem 0 a a (by simp))
    simpa [leaf] using h.start
  | succ m ih =>
    rw [tree]
    have hn := pow_pos (show (0:ℝ)<2 by norm_num) m
    have hsub := (subset_union_left (s := strip (a-2^m) (a+2^m) (tent a (2^m)))
      (t := tree m (a-2^m))).trans (subset_union_left (t := tree m (a+2^m)))
    have ht (x : ℝ) (hx : |a-x| = 2^m) :
        Route (strip (a-2^m) (a+2^m) (tent a (2^m)) ∪ tree m (a-2^m) ∪ tree m (a+2^m)) (a,2^(m+1)) (x,2^m) (2^m) := by
      have hx' := abs_le.mp hx.le
      have h := Route.line (lip_tent a (2^m)) hsub (x := a) (y := x)
        ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      rw [Real.dist_eq,hx, show tent a (2^m) x = 2^m by
        unfold tent; rw [abs_sub_comm,hx]; linarith,
        show tent a (2^m) a = 2^(m+1) by simp [tent,pow_succ,mul_comm]] at h
      exact h
    rw [show (2:ℝ)^(m+1)-1 = 2^m+(2^m-1) by rw [pow_succ]; ring]
    by_cases h : i < 2^m
    · rw [show leaf (m+1) a i = leaf m (a-2^m) i by unfold leaf; rw [pow_succ]; ring]
      exact (ht (a-2^m) (by rw [abs_of_nonneg (by linarith)]; ring)).join
        ((ih _ i h).mono (subset_union_right.trans subset_union_left))
    · rw [pow_succ] at hi
      have hj : i - 2^m < 2^m := by omega
      rw [show leaf (m+1) a i = leaf m (a+2^m) (i - 2^m) by
        unfold leaf; rw [Nat.cast_sub (not_lt.mp h)]; push_cast; rw [pow_succ]; ring]
      exact (ht (a+2^m) (by rw [abs_of_nonpos (by linarith)]; ring)).join
        ((ih _ _ hj).mono subset_union_right)

end Light.Sharp
