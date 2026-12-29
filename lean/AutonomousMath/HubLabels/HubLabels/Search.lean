import HubLabels.Scales
import HubLabels.Depth

/-! Pointwise derandomization and its application to weighted treedepth. -/
namespace HubLabels

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- The order in a connected subproblem. The comparison rows are
computed using only routes inside the subproblem. -/
theorem connected_order (G : SimpleGraph V) (c : V → ℝ) (w : ι → ℝ) (r : ι → V → ℕ)
    (hc : ∀ x, 0 < c x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i,w i = 1)
    (N : Finset V) (ne : N.Nonempty) (j : Together G N) :
    GoodOrder G N c (fun x => 200 * meanCost G c w r N x) := by
  classical
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    obtain ⟨v,hv,least⟩ := Finset.exists_min_image N c ne
    obtain ⟨base,inv⟩ := initialLoss N c (c v) w (fun i => hubs G N (r i))
      hc (hc v) hw hw1 (fun i => j.shared ne (Finset.Subset.refl _) (r i)) least
    have hb (x : V) (hx : x ∈ N) : 3*c v/8 ≤ meanCost G c w r N x := by
      have b := base x hx
      rw [loss_empty] at b
      linarith only [b,hc v]
    obtain ⟨k,hk⟩ := exists_nat_gt (price c N / (3*c v/8))
    have f : price c N < ((k:ℝ)+1)*(3*c v/8) := by
      apply (div_lt_iff₀ (by linarith only [hc v] : 0 < 3*c v/8)).mp
      exact hk.trans (lt_add_one _)
    have recU (U : Finset V) (s : U ⊆ N) (lt : U.card < N.card) :=
      ih U ⟨s,fun a => lt.not_ge (Finset.card_le_card a)⟩
    apply (scale_induction hc hw hw1 recU (Finset.Subset.refl _) ne (hc v) hb inv k f).relax
    intro x _
    linarith only [hc v]

/-- A single strict order for all target vertices. Input priority functions
may have ties, with all witnesses at a tied level counted. -/
theorem component_search (G : SimpleGraph V) (c : V → ℝ) (w : ι → ℝ) (r : ι → V → ℕ)
    (hc : ∀ x, 0 < c x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i,w i = 1) :
    ∃ σ : Rank V, ∀ x, score G c σ x ≤ 200 * ∑ i, w i * price c (hubs G Finset.univ (r i) x) := by
  classical
  have good : GoodOrder G Finset.univ c (fun x => 200 * meanCost G c w r Finset.univ x) := by
    apply pieces_order hc
    intro U p
    apply (connected_order G c w r hc hw hw1 U p.ne p.joined).relax
    intro x _
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (price_mono hc (hubs_restrict G (r i) x p.sub)) (hw i))
      (by norm_num)
  obtain ⟨s,inj,b⟩ := good
  exact ⟨⟨s,fun {x y} e => inj (Finset.mem_univ x) (Finset.mem_univ y) e⟩,
    fun x => b x (Finset.mem_univ x)⟩

/-- Apply pointwise derandomization to the uniform distribution on exactly
the replies in a successful transcript, with repetitions. -/
theorem round_transcript [Nonempty V] (G : SimpleGraph V) (c : V → ℝ) (α D : ℝ)
    (hc : ∀ x, 0 < c x) (hα : 1 ≤ α) (hopt : IsOptimum G c D)
    {p : Fin (Fintype.card V * Fintype.card V) → Rank V} {z : V → ℝ}
    (run : Transcript G c α p z) :
    ∃ r : Rank V, (∀ x, score G c r x ≤
      200 * ∑ i, ((Fintype.card V : ℝ)^2)⁻¹ * score G c (p i) x) ∧
      ∀ x, score G c r x ≤ 400 * (α + 1) * D := by
  let n := Fintype.card V
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn2 : 0 < (n : ℝ)^2 := pow_pos hn _
  let w : Fin (n*n) → ℝ := fun _ => ((n : ℝ)^2)⁻¹
  have hw (i) : 0 ≤ w i := (inv_pos.mpr hn2).le
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [← sq, mul_inv_cancel₀ hn2.ne']
  obtain ⟨σ,b⟩ := component_search G c w (fun i => (p i).val) hc hw hw1
  exact ⟨σ,b,transcript_transfer G c α D hc hα hopt run σ b⟩

end HubLabels
