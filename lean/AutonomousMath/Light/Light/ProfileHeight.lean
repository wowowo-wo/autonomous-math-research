import Light.SharpTree

namespace Light.Sharp
open Set

theorem route_short (m : ℕ) (a : ℝ) (p : P) (hp : p ∈ tree m a) :
    ∃ s, Route (tree m a) (a,2^m) p s ∧ s ≤ 2^m := by
  induction m generalizing a with
  | zero =>
    rw [tree] at hp ⊢
    obtain ⟨x,hx,rfl⟩ := hp
    rw [pow_zero]
    refine ⟨_,.line lip_flat (Subset.rfl) ⟨by linarith,by linarith⟩ hx,?_⟩
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2]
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
    · refine ⟨_,ht x hx,?_⟩
      rw [Real.dist_eq,abs_le,pow_succ]
      constructor <;> linarith [hx.1,hx.2]
    · obtain ⟨s,hs,hu⟩ := ih _ hl
      have h := ht (a-2^m) ⟨le_rfl,by linarith⟩
      rw [show tent a (2^m) (a-2^m) = 2^m by
        unfold tent; rw [abs_of_nonpos (by linarith)]; linarith] at h
      refine ⟨_,h.join (hs.mono (subset_union_right.trans subset_union_left)),?_⟩
      rw [Real.dist_eq,abs_of_nonneg (by linarith),pow_succ]; linarith
    · obtain ⟨s,hs,hu⟩ := ih _ hr
      have h := ht (a+2^m) ⟨by linarith,le_rfl⟩
      rw [show tent a (2^m) (a+2^m) = 2^m by
        unfold tent; rw [abs_of_nonneg (by linarith)]; linarith] at h
      refine ⟨_,h.join (hs.mono subset_union_right),?_⟩
      rw [Real.dist_eq,abs_of_nonpos (by linarith),pow_succ]; linarith

theorem high_point (m : ℕ) (a : ℝ) {s : ℝ} (hs : 0 < s) (hn : 2*s ≤ 2^m)
    (p : P) (hp : p ∈ tree m a) :
    ∃ q : P, 2*s ≤ q.2 ∧ ∃ u, Route (tree m a) p q u ∧ u ≤ 4*s := by
  induction m generalizing a with
  | zero =>
    rw [tree] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    rw [tree]
    exact ⟨(x,1),by simpa using hn,_,.line lip_flat Subset.rfl hx hx,by rw [dist_self];linarith⟩
  | succ m ih =>
    by_cases hh : 2*s ≤ 2^m
    · rw [tree] at hp ⊢
      rcases hp with (⟨x,hx,rfl⟩|hl)|hr
      · refine ⟨(x,tent a (2^m) x),?_,_,.line (lip_tent _ _)
          (subset_union_left.trans subset_union_left) hx hx,by rw [dist_self];linarith⟩
        dsimp [tent]
        have hx' : |x-a| ≤ 2^m := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
        linarith
      · obtain ⟨q,hq,u,hu,hu'⟩ := ih _ hh hl
        exact ⟨q,hq,u,hu.mono (subset_union_right.trans subset_union_left),hu'⟩
      · obtain ⟨q,hq,u,hu,hu'⟩ := ih _ hh hr
        exact ⟨q,hq,u,hu.mono subset_union_right,hu'⟩
    obtain ⟨u,hu,hu'⟩ := route_short _ _ p hp
    exact ⟨(a,2^(m+1)),hn,u,hu.symm,by rw [pow_succ] at hu';linarith⟩

end Light.Sharp
