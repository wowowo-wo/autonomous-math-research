import Light.TwinBridge

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

variable {u v : X p}

theorem E.witness (e : E p j x y) : ∃ k ≤ j, dist (x k) (y k) = d p j := by
  induction j generalizing x y with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y) = (src,dst) from mem_singleton_iff.mp e)
    exact ⟨0,le_rfl,by simp [src,dst,d,Real.dist_eq]⟩
  | succ j ih =>
    obtain ⟨a,b,h,⟨i,_,l,_,g⟩|⟨l,_,g⟩⟩ := children e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      obtain ⟨k,hk,he⟩ := ih h
      refine ⟨k,by omega,?_⟩
      unfold branch place
      have ne : k ≠ j+1 := by omega
      have hn : (0:ℝ) < 2 * (p j).n := by have := (p j).pos;positivity
      rw [ite_eq_right ne,ite_eq_right ne,dist_add_left,Real.dist_eq,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,sub_add_cancel_left,abs_neg,abs_div,abs_of_pos hn,← Real.dist_eq,
        dist_comm,he,d]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    refine ⟨j+1,le_rfl,?_⟩
    simp only [cross,place,ite_true,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos (dp p (j+1))]
    simp

theorem edge.exact_length (h : edge p j u v) : dist u v = d p j := by
  obtain ⟨k,_,he⟩ := E.witness h
  exact le_antisymm h.le (he ▸ coord u v k)

theorem edge.exact_midpoint (h : edge p j u v) {i : ℕ} (hi : i ≤ (p j).w) :
    dist u (leaf p j u v i) = d p j/2 ∧ dist (leaf p j u v i) v = d p j/2 := by
  obtain ⟨_,r,g⟩ := h.path (sub_zero (d p j)) hi
  have hu := r.prefix_bound g
  rw [dist_comm _ u] at hu
  have hv := r.control _ _ g _ _ r.ends.2
  rw [Real.dist_eq,abs_of_nonpos (by linarith [dp p j])] at hv
  constructor <;> linarith [h.exact_length,dist_triangle u (leaf p j u v i) v]

theorem edge.exact_row (e : edge p j u v) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ (p j).w) :
    dist (leaf p j u v a) (leaf p j u v b) = ((b:ℝ)-a)*(2*d p (j+1)) := by
  refine le_antisymm ?_ ?_
  · induction ha with
    | refl => simp
    | @step b _ ih =>
      apply (dist_triangle _ (leaf p j u v b) _).trans
      apply (add_le_add (ih (by omega)) (e.pair hb)).trans_eq
      push_cast
      ring
  have hl (i : ℕ) (hi : i ≤ (p j).w) :
      (leaf p j u v i).val = cross p j u.val v.val (2*i) := by
    apply val_pt
    obtain ⟨_,_,h⟩ := E.cross_near e (k:=2*i) (by omega)
    obtain ⟨_,hp⟩ := u.property
    exact ⟨_,hp.cat h⟩
  apply le_trans _ (coord _ _ (j+1))
  rw [hl _ (ha.trans hb),hl _ hb,dist_comm]
  simp only [cross,place,ite_true,Real.dist_eq,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (le_abs_self _)
  exact le_of_eq (by ring)

end
end Light.Twin
