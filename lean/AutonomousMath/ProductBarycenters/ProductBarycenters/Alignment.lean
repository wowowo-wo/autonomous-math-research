import ProductBarycenters.Gap

namespace Split
variable {X : Type} {d : X → X → ℝ}

def Aligned (d : X → X → ℝ) :=
  ∀ (n : ℕ) (z : Fin n → X) (ε : ℝ), 0 < ε →
    ∃ x y, ∀ i, d (z i) x + d (z i) y < d x y + ε

theorem aligned_iff [Nonempty X] (hd : Space d) (hx : Hyperconvex d) :
    Tight d ↔ Aligned d := by
  rw [gap_tight hd hx]
  constructor
  · intro h n z ε hp
    by_cases hn : n = 0
    · subst n
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨x,x,fun i => Fin.elim0 i⟩
    have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let w := (n:ℝ)⁻¹
    have wp : 0 < w := inv_pos.mpr np
    have total : (∑ _i : Fin n, w) = 1 := by
      simp [w,np.ne']
    let μ : Law X := ⟨fun f => ∑ i, w * f (z i),
      n,z,fun _ => w,fun _ => wp.le,total,fun _ => rfl⟩
    obtain ⟨x,y,hxy⟩ := h μ (w*ε) (mul_pos wp hp)
    refine ⟨x,y,fun i => ?_⟩
    let g (j : Fin n) := d (z j) x + d (z j) y
    have nn (j : Fin n) : 0 ≤ w * g j - w * d x y := by
      apply sub_nonneg.mpr
      apply mul_le_mul_of_nonneg_left _ wp.le
      unfold g
      rw [hd.symm (z j) x]
      exact hd.tri x (z j) y
    have bound := Finset.single_le_sum (f:=fun j => w * g j - w * d x y)
      (fun j _ => nn j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul] at bound
    change (∑ j, w * g j) < d x y + w * ε at hxy
    change g i < d x y + ε
    apply lt_of_mul_lt_mul_left _ wp.le
    rw [mul_add]
    linarith
  intro h μ ε hp
  obtain ⟨n,z,w,hw,_,rep⟩ := μ.repr
  obtain ⟨x,y,hxy⟩ := h n z (ε/2) (by linarith)
  refine ⟨x,y,lt_of_le_of_lt ?_ (show d x y + ε/2 < d x y + ε by linarith)⟩
  conv_rhs => rw [← μ.const (d x y + ε/2)]
  rw [rep,rep]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i).le (hw i)

end Split
