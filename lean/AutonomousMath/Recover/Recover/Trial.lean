import Recover.Rows
import Recover.Token
import Recover.Align

/-! # Accounting for all row predictions and all interruptions -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}

def trialCost (D : ℕ) (F : Certificates X) (d : Table X) :=
  (Fintype.card X:ℝ)*D + 4*(F d).card +
  (32*Fintype.card X + 216*(F d).card) * ((Fintype.card X:ℝ)/D)

theorem trial (p : Predictor U P D) (hm : AllMetric U) (hd : 0 < D)
    (F : Certificates X) (hf : ∀ d ∈ U, Symmetric (F d) ∧ Cert d (F d))
    (finish : ∀ (k : Account U P D) (S : Domain X), S ⊆ U →
      ∀ A, Phase k S A → Plan P S (k.bill S)) :
    Plan P U (fun d => 100*p.funds U d + trialCost D F d) := by
  let n : ℝ := Fintype.card X
  let B : Bill X := fun d => 4*(F d).card + 200*(n/D)*(F d).card
  let a : X → Bill X := fun z d => 4 * (2 + incoming (F d) z)
  have ha : ∀ x, ∀ d ∈ U, 0 ≤ a x d := by
    intro x d _
    unfold a
    have := incoming_nonneg (F d) x
    positivity
  have hb : ∀ d ∈ U, 0 ≤ B d := by
    intro d _
    unfold B n
    positivity
  have go : ∀ T, T ⊆ U → ∀ V, Plan P T
      (fun d => B d + 100*p.funds T d + paid a V d univ) := by
    intro T sub V
    let k : Account U P D := ⟨p,V,F,hf,hm,hd⟩
    refine (verify k T sub (finish k)).mono ?_
    intro d _
    have h : paid a V d univ = 4 * ∑ z, (2 + incoming (F d) z) * err d z (V z) := by
      simp [paid,a, mul_sum, mul_assoc]
    rw [h]
    unfold Account.bill
    dsimp only [k,B,n]
    have hv := mul_le_mul_of_nonneg_left (vertex_le (F d) T)
      (show 0 ≤ 100*((Fintype.card X:ℝ)/D) by positivity)
    linarith [ordinary_le V d (F d) T]
  refine (learn_set p B a U (Set.Subset.refl _) hd ha hb go univ 0).mono ?_
  intro d _
  have aa : ∑ z, a z d = 4*(n*2 + (F d).card) := by
    simp [a,n,← mul_sum,sum_add_distrib,sum_incoming]
  simp only [sdiff_self, Finset.bot_eq_empty, paid, sum_empty, add_zero, leftCost,
    sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, aa]
  unfold trialCost B n
  exact le_of_eq (by ring)

end
end Recover
