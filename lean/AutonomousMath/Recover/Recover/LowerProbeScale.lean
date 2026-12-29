import Recover.LowerProbeTree

/-! # Accuracy after normalizing the input diameter -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} {C I Ω : Type*} [Fintype C] [Fintype I] [Nonempty I] [Fintype Ω]

/-- A positive common divisor at most six permits rescaling of an estimate
with error strictly below one twelfth to one with error below one half. -/
theorem probe_lower_scaled
    (D : (C → I) → Table X) (hgap : UnitGap D) (ht : OneTest D)
    (H : ℝ) (hH : 0 < H) (hH' : H ≤ 6)
    (w : Ω → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (A : Ω → (C → I) → Table X) (Q : Ω → (C → I) → Finset (X × X))
    (hc : ProbeConsistent (fun z x y => D z x y / H) A Q)
    (ha : Reliable w (1/12) A (fun z x y => D z x y / H)) :
    ∃ z, (Fintype.card C : ℝ) * (Fintype.card I - 1 : ℝ) / 6 ≤
      ∑ t, w t * ((Q t z).card : ℝ) := by
  let B (t : Ω) (z : C → I) : Table X := fun x y => H * A t z x y
  apply probe_lower D hgap ht w hw hw1 B Q
  · intro t z u h
    obtain ⟨p, hz, hu, neq⟩ := hc t z u fun e => h (by unfold B; rw [e])
    exact ⟨p, hz, hu, fun e => neq (congrArg (fun a : ℝ => a / H) e)⟩
  · intro z
    apply (ha z).trans
    unfold tapeMass
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hw t)
    have better : Accurate (1/12) (A t z) (fun x y => D z x y / H) →
        Accurate (1/2) (B t z) (D z) := by
      intro h x y
      have e : B t z x y - D z x y = H * (A t z x y - D z x y / H) := by
        rw [mul_sub, mul_div_cancel₀ _ hH.ne']
      rw [e, abs_mul, abs_of_pos hH]
      exact (mul_lt_mul_of_pos_left (h x y) hH).trans_le (by linarith)
    split
    · next h => rw [ite_eq_left (better h)]
    · split <;> simp

/-- The normalized estimate version for adaptive decision trees. -/
theorem ProbeTree.lower_scaled
    (D : (C → I) → Table X) (hgap : UnitGap D) (ht : OneTest D)
    (H : ℝ) (hH : 0 < H) (hH' : H ≤ 6)
    (w : Ω → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (T : Ω → ProbeTree X)
    (ha : Reliable w (1/12) (fun t z => (T t).output (fun x y => D z x y / H))
      (fun z x y => D z x y / H)) :
    ∃ z, (Fintype.card C : ℝ) * (Fintype.card I - 1 : ℝ) / 6 ≤
      ∑ t, w t * ((T t).queries (fun x y => D z x y / H) : ℝ) := by
  obtain ⟨z, hz⟩ := probe_lower_scaled D hgap ht H hH hH' w hw hw1 _ _
    (ProbeTree.consistent T _) ha
  refine ⟨z, hz.trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hw t))⟩
  exact Nat.cast_le.mpr (ProbeTree.card_trace_le _ _)

end
end Recover
