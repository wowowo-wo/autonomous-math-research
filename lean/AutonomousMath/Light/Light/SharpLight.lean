import Light.SharpLeaf

namespace Light.Sharp
open Set

theorem leaves_obstruct (m : ℕ) (a : ℝ) :
    letI := netMetric (tree_linked m a)
    ∃ o : Net (tree m a), ∀ C, Controls (dist o) C → (2:ℝ)^m - 1 ≤ C := by
  let _ := netMetric (tree_linked m a)
  have hn := pow_pos (show (0:ℕ)<2 by decide) m
  let o : Net (tree m a) := ⟨(a,2^m),(leaf_route m a 0 hn).mem.1⟩
  let p (i : ℕ) (hi : i < 2^m) : Net (tree m a) := ⟨(leaf m a i,1),(leaf_route m a i hi).mem.2⟩
  have hp (i : ℕ) (hi : i < 2^m) : dist o (p i hi) = 2^m-1 := by
    refine le_antisymm (cost_le (leaf_route m a i hi)) ?_
    apply le_trans _ (cost_lb (tree_linked m a) o (p i hi))
    rw [Prod.dist_eq]
    apply le_trans _ (le_max_right _ _)
    exact le_abs_self _
  have hb (i : ℕ) (hi : i < 2^m) : leaf m a i ∈ Icc (a-2^m) (a+2^m) := by
    have h : (i:ℝ)+1 ≤ 2^m := by exact_mod_cast hi
    unfold leaf
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],by linarith⟩
  have hs : strip (a-2^m) (a+2^m) (fun _ => 1) ⊆ tree m a := by
    rintro _ ⟨x,hx,rfl⟩
    exact base_mem m a x hx
  have ch (i : ℕ) (hi : i < 2^m) :
      Chain (dist o ⁻¹' {2^m-1}) 2 (p 0 hn) (p i hi) := by
    refine ⟨hp 0 hn,?_⟩
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have h := Nat.lt_of_succ_lt hi
      refine (ih h).tail ⟨?_,hp _ hi⟩
      apply le_trans (cost_le (u := p i h) (v := p (i+1) hi)
        (Route.line lip_flat hs (hb i h) (hb _ hi)))
      rw [Real.dist_eq,abs_le]
      unfold leaf
      push_cast
      constructor <;> linarith
  refine ⟨o,fun C hc => ?_⟩
  let i := (2:ℕ)^m-1
  have hi : i < 2^m := Nat.sub_lt hn Nat.one_pos
  have hh := hc 2 (by norm_num) _ (by simp) _ _ (ch i hi)
  have hd : dist (p 0 hn).val (p i hi).val ≤ C*2 :=
    (cost_lb (tree_linked m a) _ _).trans hh
  rw [Prod.dist_eq] at hd
  have hdist : dist (leaf m a 0) (leaf m a i) ≤ C*2 := (le_max_left _ _).trans hd
  rw [Real.dist_eq,abs_le] at hdist
  dsimp [leaf,i] at hdist
  rw [Nat.cast_sub hn] at hdist
  push_cast at hdist
  linarith

end Light.Sharp
