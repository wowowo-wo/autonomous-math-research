import PlanarHull.Finite

/-! # A finite set of coordinates determines the sup distance -/


namespace PlanarHull
noncomputable section


variable {I A : Type*} [Fintype I] [Nonempty I] {n : ℕ} {w : ℤ → ℕ}

def supGap (z : A → I → ℝ) (a b : A) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |z a i - z b i|)

theorem supGap.max (z : A → I → ℝ) (a b : A) :
    ∃ i, |z a i - z b i| = supGap z a b := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := I))
    (fun i => |z a i - z b i|)
  exact ⟨i,e.symm⟩

theorem supGap.le (z : A → I → ℝ) (a b : A) (i : I) :
    |z a i - z b i| ≤ supGap z a b :=
  Finset.le_sup' (fun j => |z a j - z b j|) (Finset.mem_univ i)

theorem supGap.metric (z : A → I → ℝ) : Metric (supGap z) := by
  constructor
  · intro a
    obtain ⟨i,e⟩ := supGap.max z a a
    rw [← e,sub_self,abs_zero]
  · intro a b
    unfold supGap
    simp only [abs_sub_comm (z a _)]
  intro a b c
  obtain ⟨i,e⟩ := supGap.max z a c
  rw [← e]
  exact (abs_sub_le _ (z b i) _).trans (add_le_add (supGap.le z a b i) (supGap.le z b c i))

theorem contains_box (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k)))
    (z : A → I → ℝ) (size : Fintype.card I ≤ n) (coord : ∀ a i, 0 ≤ z a i ∧ z a i ≤ n) :
    ∃ F : A → Pt → ℝ, Isometric w (supGap z) F := by
  have hn := Fintype.card_pos (α := I)
  obtain ⟨B⟩ := bands (2*n) (by omega)
  exact B.box size (supGap.metric z) z coord (supGap.le z) (supGap.max z)

/-- Every positive integer side and every nonempty finite index set are allowed. -/
theorem cubes (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k)))
    (I : Type*) [Fintype I] [Nonempty I] (l : ℝ) :
    ∃ F : (I → Set.Icc (0:ℝ) l) → Pt → ℝ,
      Isometric w (supGap (fun (z : I → Set.Icc (0:ℝ) l) i => (z i).val)) F := by
  obtain ⟨k,hk⟩ := exists_nat_gt l
  apply contains_box bands _ (Nat.le_add_right _ k)
  intro a i
  exact ⟨(a i).property.1,(a i).property.2.trans
    (hk.le.trans (by exact_mod_cast Nat.le_add_left k (Fintype.card I)))⟩

end
end PlanarHull
