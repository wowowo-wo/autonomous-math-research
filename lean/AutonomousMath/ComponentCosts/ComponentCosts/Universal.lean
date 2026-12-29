import ComponentCosts.Decision
import ComponentCosts.Encode

namespace ComponentCosts

open Module Slots

/-- Each birth may only use its prescribed span. Each demand names the
births that are available to it. One directed instance tests whether the
total dimension of a choice of birth spaces can be kept within the budget. -/
theorem subspace_normal_form {I J : Type} [Fintype I] [Fintype J] {m p q : ℕ}
    (H : I → Fin m → Fin p → ℤ) (T : J → Fin m → Fin q → ℤ)
    (uses : J → Finset I) (a : ℕ) :
    ∃ (G : Type) (_ : Finite G) (U : G → Set G), (∀ i, i ∉ U i) ∧
    ∀ (K : Type) [Field K], fractional K U = 3 ∧
      ∀ (d r : ℕ), 0 < d →
        (LinearBroadcast K U d r ↔ 3*d < r ∨ (3*d = r ∧
          Affordable (fun i => repeated K (Fin d → K) (H i))
            (fun j => repeated K (Fin d → K) (T j)) uses (a*d))) := by
  obtain ⟨L,R,eqs⟩ := unsigned (lhs H uses a q) (rhs T I p a)
  obtain ⟨G,hG,U,hu,h⟩ := equation_normal_form L R
  refine ⟨G,hG,U,hu,?_⟩
  intro K _
  refine ⟨(h K).1,?_⟩
  intro d r hd
  have dim : finrank K (Fin a → Fin d → K) = a*d := by
    rw [finrank_pi_fintype]
    simp
  rw [(h K).2 d r hd,← dim]
  simp only [eqs K (Fin d → K)]
  rw [encode_iff H T uses a K (Fin d → K)]

end ComponentCosts
