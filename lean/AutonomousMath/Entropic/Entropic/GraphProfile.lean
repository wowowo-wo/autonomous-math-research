import Entropic.Adjacency
import Entropic.Comparison
import Entropic.DartLaw

namespace Entropic
open Real Finset
noncomputable section

variable {X : Type} [Fintype X]

/-- The combined hypothesis uses the upper spectrum for entropy and the
squared eigenvalues for mixing. -/
theorem graph_spectral_bounds (G : SimpleGraph X) [DecidableRel G.Adj]
    {d : ℕ} (hd : 3 ≤ d) (hG : G.IsRegularOfDegree d) {ρ γ : ℝ} (hu : γ ≤ 1)
    (hb : AdjacencyBound G d (fun μ => μ ≤ ρ ∧ μ ^ 2 ≤ 1 - γ)) :
    let Q := (ofGraph G hd hG).kernel
    Upper Q ρ ∧ ∀ a : X → ℝ, mass a = 0 →
      ip (Q.act a) (Q.act a) ≤ (1 - γ) * ip a a := by
  let Q := (ofGraph G hd hG).kernel
  have h := graph_bound G hd hG hb
  have h₁ : Q.EigenBound (fun μ => μ ≤ ρ) := fun μ f hf hz he => (h μ f hf hz he).1
  have h₂ : Q.EigenBound (fun μ => |μ| ≤ √(1-γ)) := by
    intro μ f hf hz he
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (h μ f hf hz he).2
  refine ⟨Kernel.upper_of_eigenvalues h₁, ?_⟩
  have abs := Kernel.absolute_of_eigenvalues h₂
  rwa [Real.sq_sqrt (sub_nonneg.mpr hu)] at abs

theorem Regular.information (G : Regular X) (f : X × X → ℝ) (legal : G.Legal f)
    (hf : Law f) {q : ℝ} (hq : 1 < q) (u : ℝ) :
    informationTail f q G.space.card u = G.tail f (q ^ u / G.space.card) := by
  apply informationTail_eq f hf.pos G.space _ hq (G.space_pos legal hf)
  intro p hp
  exact legal _ _ (mt (G.mem_space p).mpr hp)

/-- Theorem 5.1 for any law on the directed edges of a regular simple graph.
Both tails use the strict information threshold, including at atoms of the law. -/
theorem graph_profile (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1) :
    let q := (d : ℝ) - 1
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
        (hG : G.IsRegularOfDegree d),
      ∀ δ : ℝ, 0 ≤ δ →
        AdjacencyBound G d (fun μ => μ ≤ tree q + δ ∧ μ ^ 2 ≤ 1 - γ) →
      ∀ f : G.Dart → ℝ, Law f → ∀ (t : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
      let n := d * (Fintype.card X : ℝ)
      let L := logb q (1/ε)
      let A := C * (1 + δ * min (t : ℝ) (logb q n)) / ε
      let R := ofGraph G hd hG
      informationTail f q n (t + L) - ε ≤ R.tv (R.walk (dartLift G f) t) ∧
      R.tv (R.walk (dartLift G f) t) ≤ informationTail f q n (t - A) + ε := by
  let q := (d : ℝ) - 1
  have hq : 2 ≤ q := by unfold q; linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  have hq' : 1 < q := by linarith
  obtain ⟨C,hC,h⟩ := comparison q γ hq hg hu
  refine ⟨C,hC,?_⟩
  intro X _ G _ hG δ hδ hb f hf t ε he he' n L A R
  have legal : R.Legal (dartLift G f) := by
    intro x y hxy
    rw [graph_neighbors, G.mem_neighborFinset] at hxy
    simp [dartLift,hxy]
  have law : Law (dartLift G f) := by
    refine ⟨fun p => ?_,(dartLift_sum G f).trans hf.total⟩
    unfold dartLift
    split
    · exact hf.pos _
    exact le_rfl
  obtain ⟨upper,gap⟩ := graph_spectral_bounds G hd hG hu hb
  have est := h X R rfl δ hδ upper gap _ legal law t ε he (by linarith)
  have card : n = R.space.card := by rw [R.space_card,Nat.cast_mul]; rfl
  have shiftEq : A = C * ((1 + horizon q R.space.card t * δ) / ε) := by
    unfold A horizon
    rw [card, mul_comm δ, mul_div_assoc]
    rfl
  rw [← dartLift_information G f, ← dartLift_information G f, card,
    R.information _ legal law hq', R.information _ legal law hq',
    information_early hq' (R.space_pos legal law) he t, information_late hq' t A, shiftEq]
  exact est

end
end Entropic
