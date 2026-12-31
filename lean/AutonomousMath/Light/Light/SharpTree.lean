import Light.SharpPaths

namespace Light.Sharp
open Set

noncomputable def tent (a n x : ℝ) := 2*n - |x-a|

theorem lip_tent (a n : ℝ) : LipschitzWith 1 (tent a n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [tent,Real.dist_eq,NNReal.coe_one,one_mul]
  rw [show (2*n-|x-a|)-(2*n-|y-a|) = |y-a| - |x-a| by ring]
  simpa [abs_sub_comm y x] using abs_abs_sub_abs_le_abs_sub (y-a) (x-a)

theorem lip_flat : LipschitzWith 1 (fun _ : ℝ => (1:ℝ)) :=
  (LipschitzWith.const _).weaken zero_le_one

noncomputable def tree : ℕ → ℝ → Set P
  | 0, a => strip (a-1) (a+1) (fun _ => 1)
  | m+1, a => strip (a-2^m) (a+2^m) (tent a (2^m)) ∪
      tree m (a-2^m) ∪ tree m (a+2^m)

theorem route_root (m : ℕ) (a : ℝ) (p : P) (hp : p ∈ tree m a) :
    ∃ s, Route (tree m a) (a,2^m) p s := by
  induction m generalizing a with
  | zero =>
    rw [tree] at hp ⊢
    obtain ⟨x,hx,rfl⟩ := hp
    rw [pow_zero]
    exact ⟨_,.line lip_flat (Subset.rfl) ⟨by linarith,by linarith⟩ hx⟩
  | succ m ih =>
    rw [tree] at hp ⊢
    have hn := pow_pos (show (0:ℝ)<2 by norm_num) m
    have hsub := (subset_union_left (s := strip (a-2^m) (a+2^m) (tent a (2^m)))
      (t := tree m (a-2^m))).trans (subset_union_left (t := tree m (a+2^m)))
    have ht (x : ℝ) (hx : x ∈ Icc (a-2^m) (a+2^m)) :=
      Route.line (lip_tent a (2^m)) hsub (x := a) ⟨by linarith,by linarith⟩ hx
    have ha : tent a (2^m) a = 2^(m+1) := by simp [tent,pow_succ,mul_comm]
    simp only [ha] at ht
    rcases hp with (⟨x,hx,rfl⟩|hl)|hr
    · exact ⟨_,ht x hx⟩
    · obtain ⟨s,hs⟩ := ih _ hl
      have h := ht (a-2^m) ⟨le_rfl,by linarith⟩
      rw [show tent a (2^m) (a-2^m) = 2^m by
        unfold tent; rw [abs_of_nonpos (by linarith)]; linarith] at h
      exact ⟨_,h.join (hs.mono (subset_union_right.trans subset_union_left))⟩
    · obtain ⟨s,hs⟩ := ih _ hr
      have h := ht (a+2^m) ⟨by linarith,le_rfl⟩
      rw [show tent a (2^m) (a+2^m) = 2^m by
        unfold tent; rw [abs_of_nonneg (by linarith)]; linarith] at h
      exact ⟨_,h.join (hs.mono subset_union_right)⟩

theorem tree_linked (m : ℕ) (a : ℝ) : Linked (tree m a) := by
  intro p hp q hq
  obtain ⟨_,h⟩ := route_root m a p hp
  obtain ⟨_,k⟩ := route_root m a q hq
  exact ⟨_,h.symm.join k⟩

end Light.Sharp
