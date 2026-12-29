import RankFour.SignedWords

namespace RankFour.Signed

variable {α β K E : Type} [Field K] [AddCommGroup E] [Module K E]

private theorem exact_value [FiniteDimensional K E] (W : β → FreeGroup α)
    (neg : β → Bool) (v : α → (Module.End K E)ˣ) :
    Realizes W neg 0 v ↔ ∀ b, value W neg v b = 1 := by
  rw [exact_iff]
  apply forall_congr'
  intro b
  rw [← Units.val_inj]
  unfold value
  by_cases h : neg b = true
  · simp [h, neg_eq_iff_eq_neg]
  · simp [h]

private def good (X : (Module.End K E)ˣ) :=
  X ^ 2 = 1 ∧ Module.finrank K (LinearMap.range (X.val - 1)) ≤ 1

private theorem good_one : good (1 : (Module.End K E)ˣ) := by
  refine ⟨one_pow _, ?_⟩
  rw [Units.val_one, sub_self, LinearMap.range_zero, Submodule.finrank_eq_zero.mpr rfl]
  exact Nat.zero_le _

private theorem good_value (W : β → FreeGroup α)
    (neg : β → Bool) (v : α → (Module.End K E)ˣ)
    (r : Realizes W neg 1 v) (h : ∀ b, (FreeGroup.lift v (W b)) ^ 2 = 1)
    (b : β) : good (value W neg v b) := by
  have rr := r b
  unfold value
  split
  · rename_i e
    rw [ite_eq_left e] at rr
    refine ⟨(neg_sq _).trans (h b), ?_⟩
    rw [Units.val_neg, ← LinearMap.range_neg, neg_sub, sub_neg_eq_add]
    rw [sub_neg_eq_add, add_comm] at rr
    exact rr
  · rename_i e
    rw [ite_eq_right e] at rr
    exact ⟨h b, rr⟩

/-- The same finite family of tests works in all positive sizes and all
subgroups containing the three signed permutations. -/
theorem compile_subgroup [Finite β] (W : β → FreeGroup α) (neg : β → Bool) :
    ∃ (I T : Type) (_ : Finite I) (_ : Finite T) (_ : Nonempty I) (s : CycleGraph.Data I T),
    ∀ (K : Type) [Field K] (d : ℕ) [NeZero d] (H : Subgroup (Module.End K (Fin d → K))ˣ),
    cycle ∈ H → signs ∈ H → reorder ∈ H →
    (∃ v : I → (Module.End K (Fin d → K))ˣ, (∀ j, v j ∈ H) ∧
      ∀ t, (s.product v t) ^ 2 = 1 ∧
        Module.finrank K (LinearMap.range ((s.product v t).val - 1)) ≤ 1) ∧
    ((∃ v : I → (Module.End K (Fin d → K))ˣ, (∀ j, v j ∈ H) ∧
      ∀ t, s.product v t = 1) ↔
     ∃ v : α → (Module.End K (Fin d → K))ˣ, (∀ a, v a ∈ H) ∧ Realizes W neg 0 v) := by
  let W' := switched W neg
  let neg' : β ⊕ Fin 2 → Bool := Sum.elim neg (fun _ => false)
  obtain ⟨I, T, fi, ft, ni, s, hs⟩ := compile_words W' neg'
  refine ⟨I, T, fi, ft, ni, s, ?_⟩
  intro K _ d _ H a b c
  obtain ⟨ext, extract⟩ := hs H
  obtain ⟨⟨v, hv, r, h⟩, iff⟩ := amplify_in W neg K d H a b c
  constructor
  · obtain ⟨u, hu, e⟩ := ext v hv
    refine ⟨u, hu, fun t => ?_⟩
    change good (s.product u t)
    rcases e t with et | ⟨z, et⟩
    · rw [et]
      exact good_one
    · rw [et]
      exact good_value W' neg' v r h z
  rw [← iff]
  constructor
  · rintro ⟨u, hu, e⟩
    obtain ⟨w, hw, g⟩ := extract u hu e
    exact ⟨w, hw, (exact_value W' neg' w).mpr g⟩
  · rintro ⟨w, hw, g⟩
    obtain ⟨u, hu, e⟩ := ext w hw
    refine ⟨u, hu, fun t => ?_⟩
    rcases e t with et | ⟨z, et⟩
    · exact et
    · exact et.trans ((exact_value W' neg' w).mp g z)

/-- Compilation into four-cycle tests preserves exact solvability at each
size and admits an involutory assignment with rank errors at most one. -/
theorem compile [Finite β] (W : β → FreeGroup α) (neg : β → Bool) :
    ∃ (I T : Type) (_ : Finite I) (_ : Finite T) (s : CycleGraph.Data I T),
    ∀ (K : Type) [Field K] (d : ℕ) [NeZero d],
    (∃ v : I → (Module.End K (Fin d → K))ˣ, ∀ t, (s.product v t) ^ 2 = 1 ∧
      Module.finrank K (LinearMap.range ((s.product v t).val - 1)) ≤ 1) ∧
    ((∃ v : I → (Module.End K (Fin d → K))ˣ, ∀ t, s.product v t = 1) ↔
     ∃ v : α → (Module.End K (Fin d → K))ˣ, Realizes W neg 0 v) := by
  obtain ⟨I, T, fi, ft, _, s, h⟩ := compile_subgroup W neg
  refine ⟨I, T, fi, ft, s, ?_⟩
  intro K _ d _
  simpa using h K d ⊤ (by simp) (by simp) (by simp)

end RankFour.Signed
