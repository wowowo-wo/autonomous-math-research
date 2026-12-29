import ComponentCosts.Classification
import ComponentCosts.RationalBudget

namespace ComponentCosts.Observations

open Module Slots

variable {μ : ℝ} {S : Set ℝ}

/-- A common real rate gives the same attainment profiles as a common
positive integral rate. One attained block in any field fixes a rational
threshold for every field. The empty profile needs no threshold. -/
theorem common_rate_iff (hμ : 1 ≤ μ) (bad : Obstruction S (μ*μ))
    (D : ∀ (K : Type), [Field K] → ℕ → Prop) :
    (∃ (P : Input 1) (s : ℝ), P.onScales S ∧
      ∀ (K : Type) [Field K], P.rate hμ K = s ∧
        ∀ d : ℕ, 0 < d → (d ∈ P.attaining hμ K ↔ D K d)) ↔
    (∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L R : β → Expr α),
      ∀ (K : Type) [Field K] (d : ℕ), 0 < d →
        (D K d ↔ ∃ v : α → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v)) := by
  constructor
  · rintro ⟨P,s,_,h⟩
    by_cases hit : ∃ (F : Type) (_ : Field F) (b : ℕ), 0 < b ∧ D F b
    · obtain ⟨F,field,b,hb,hD⟩ := hit
      let a := P.cost hμ F b
      have ratio : (a : ℝ) / b = s :=
        ((P.mem_attaining_iff hμ F hb).mp (((h F).2 b hb).mpr hD)).trans (h F).1
      obtain ⟨α,β,hα,hβ,L,R,law⟩ := rational_budget P hμ a b hb
      refine ⟨α,β,hα,hβ,L,R,?_⟩
      intro K _ d hd
      rw [← law K d, ← (h K).2 d hd, P.mem_attaining_iff hμ K hd]
      have lower := P.rate_le hμ K hd
      rw [show P.rate hμ K = (a : ℝ) / b from (h K).1.trans ratio.symm] at lower ⊢
      rw [show ((P.cost hμ K d : ℝ) / d = (a : ℝ) / b) ↔
          (P.cost hμ K d : ℝ) / d ≤ (a : ℝ) / b from
          ⟨fun e => e.le, fun le => le_antisymm le lower⟩,
        div_le_div_iff₀ (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hb), mul_comm _ (b : ℝ)]
      exact_mod_cast Iff.rfl
    · refine ⟨Unit,Unit,inferInstance,inferInstance,fun _ => .const 1,fun _ => .const 0,?_⟩
      intro K inst d hd
      let : NeZero d := ⟨hd.ne'⟩
      constructor
      · exact fun hD => (hit ⟨K,inst,d,hd,hD⟩).elim
      · rintro ⟨v,hv⟩
        have impossible : (1 : End K (Fin d → K)) = 0 := by
          simpa only [Expr.eval,Int.cast_one,Int.cast_zero] using hv ()
        exact (one_ne_zero impossible).elim
  · intro eq
    obtain ⟨P,n,hP,_,h⟩ := (profile_iff hμ bad D).mpr eq
    exact ⟨P,n,hP,h⟩

end ComponentCosts.Observations
