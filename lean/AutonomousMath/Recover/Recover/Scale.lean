import Recover.ScaleCert

/-! # Normalized grid metrics and the two query regimes -/

namespace Recover.Grid

variable {h f p m n K S : ℕ}

theorem normalized_diameter (m : ℕ) (hf : 2 ≤ f) (u : Secret h f p) :
    (∀ x y, padded m u x y / 6 ≤ 1) ∧ ∃ x y, padded m u x y / 6 = 1 := by
  obtain ⟨x,y,hxy⟩ := padded_diameter m hf u
  refine ⟨fun z w => (div_le_one (by norm_num : (0 : ℝ) < 6)).mpr
    (padded_bound m u z w), x, y, ?_⟩
  norm_num [hxy]

theorem normalized_spectrum (m : ℕ) (u : Secret h f p) {x y : Padded h f p m}
    (he : x ≠ y) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧ padded m u x y / 6 = k / 6 := by
  obtain ⟨k,lo,hi,eq⟩ := padded_spectrum m u he
  exact ⟨k,lo,hi,by rw [eq]⟩

theorem Dimensions.compare (dim : Dimensions n K S h f p m) :
    min ((n : ℝ)^2) (Real.sqrt ((n : ℝ) * K * S)) / 100000 ≤
      (Fintype.card (Cell h × Fin f) : ℝ) * (Fintype.card (Fin p) - 1 : ℝ) / 6 := by
  rw [card_index, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
  rw [div_le_iff₀ (by norm_num), mul_comm _ (100000 : ℝ)]
  exact dim.work

/-- On the original integer tables the required accuracy is one half.
The dimensions are chosen before the randomized query tree is specified. -/
theorem Dimensions.tree_cost (dim : Dimensions n K S h f p m)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (T : Ω → ProbeTree (Padded h f p m))
    (ha : Reliable w (1/2) (fun t z => (T t).output (padded m z)) (padded m)) :
    ∃ u : Secret h f p, min ((n : ℝ)^2) (Real.sqrt ((n : ℝ) * K * S)) / 100000 ≤
      ∑ t, w t * ((T t).queries (padded m u) : ℝ) := by
  let : Nonempty (Fin p) := ⟨⟨0,lt_of_lt_of_le (by decide : 0 < 2) dim.choices⟩⟩
  obtain ⟨u,hu⟩ := ProbeTree.lower (padded m) padded_gap padded_test w hw hw1 T ha
  exact ⟨u,dim.compare.trans hu⟩

end Recover.Grid
