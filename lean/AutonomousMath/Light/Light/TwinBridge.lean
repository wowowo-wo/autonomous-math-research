import Light.TwinRoutes

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

variable {u v : X p}
theorem edge.pair (e : edge p j u v) {i : ℕ} (hi : i < (p j).w) :
    dist (leaf p j u v i) (leaf p j u v (i+1)) ≤ 2*d p (j+1) := by
  have h := (E.cross_step e (k:=2*i) (by omega)).lift.le
  have k := (E.cross_step e (k:=2*i+1) (by omega)).lift.le
  unfold leaf
  rw [show 2*(i+1) = 2*i+1+1 by omega,two_mul (d p (j+1))]
  exact (dist_triangle _ _ _).trans (add_le_add h k)

theorem edge.span (e : edge p j u v) (hw : (p j).n ≤ 2*(p j).w) :
    (1/2:ℝ)*d p j ≤ dist (leaf p j u v 0) (leaf p j u v (p j).w) := by
  have hw' : (p j).n ≤ (2:ℝ)*(p j).w := by exact_mod_cast hw
  have hpos := (p j).pos
  apply le_trans _ (coord _ _ (j+1))
  unfold leaf
  have h0 := (E.cross_step e (k:=0) (by omega)).live.1
  have h1 := (E.cross_step e (k:=2*(p j).w-1) (by omega)).live.2
  rw [Nat.sub_add_cancel (by omega)] at h1
  rw [Nat.mul_zero,val_pt h0,val_pt h1]
  simp only [cross,place,ite_true,Real.dist_eq,Nat.cast_zero,Nat.cast_mul,
    Nat.cast_ofNat]
  apply le_trans _ (neg_le_abs _)
  linarith [ratio p j,mul_le_mul_of_nonneg_right hw' (dp p (j+1)).le]

def bridge (p : Plan) (j : ℕ) (u v : X p) : Set (X p) :=
  leaf p j u v '' Iic (p j).w

theorem edge.chain (e : edge p j u v) :
    Chain (bridge p j u v) (2*d p (j+1)) (leaf p j u v 0) (leaf p j u v (p j).w) := by
  refine ⟨⟨0,Nat.zero_le _,rfl⟩,?_⟩
  suffices ∀ i ≤ (p j).w, Relation.ReflTransGen
    (fun s t => dist s t ≤ 2*d p (j+1) ∧ t ∈ bridge p j u v) (leaf p j u v 0)
    (leaf p j u v i) from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact .refl
  | succ i ih => exact (ih (by omega)).tail ⟨e.pair hi,_,hi,rfl⟩

end
end Light.Twin
