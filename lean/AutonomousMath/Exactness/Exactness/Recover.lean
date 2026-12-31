import Exactness.FiniteCut

namespace Exactness
open Classical Finset Filter Topology
noncomputable section
variable {X I : Type} [LinearOrder I] [IsWellOrder I (· < ·)] (μ : Charge X) (C : I → Set X)

theorem recovered (i : I) (J : Finset I) (low : ∀ j ∈ J, j ≤ i) (t : ℝ)
    (bound : ∀ F : Finset I, (∀ j ∈ F, j ≤ i) → ∑ j ∈ F, atom μ C j ≤ t) :
    μ.mass (cover C J) ≤ t := by
  induction i using (IsWellOrder.wf (r := @LT.lt I _)).induction generalizing J t with
  | h i ih =>
    have prev (F : Finset I) (hF : ∀ j ∈ F, j < i) :
        μ.mass (cover C F) ≤ t - atom μ C i := by
      by_cases ne : F.Nonempty
      · let j := F.max' ne
        have ji := hF j (F.max'_mem ne)
        apply ih j ji F (fun k hk => le_max' _ _ hk)
        intro E hE
        have ni : i ∉ E := fun hi => ji.not_ge (hE i hi)
        have b := bound (insert i E) (by
          intro k hk
          rcases mem_insert.mp hk with rfl|hk
          · exact le_rfl
          exact (hE k hk).trans ji.le)
        rw [sum_insert ni] at b
        linarith
      rw [not_nonempty_iff_eq_empty.mp ne]
      have b := bound {i} (by simp)
      rw [sum_singleton] at b
      rw [show cover C ∅ = ∅ by ext; simp [cover],μ.empty]
      linarith
    have e : μ.mass (cover C J) - (t - atom μ C i) ≤ atom μ C i := by
      apply le_ciInf
      intro F
      let E := (F ∪ J).filter (· < i)
      have a := prev E (fun j hj => (mem_filter.mp hj).2)
      have b : cover C J ⊆ cover C E ∪ C i := by
        rintro x ⟨k,hk,hx⟩
        rcases (low k hk).eq_or_lt with rfl|lt
        · exact Or.inr hx
        exact Or.inl ⟨k,mem_filter.mpr ⟨mem_union_right _ hk,lt⟩,hx⟩
      have d := μ.mono b
      rw [μ.incr] at d
      have l : μ.mass (C i \ cover C E) ≤ μ.mass (remnant C F i) :=
        μ.mono (remnant_antitone C (subset_union_left (s₁ := F) (s₂ := J)) i)
      linarith
    linarith

end
end Exactness
