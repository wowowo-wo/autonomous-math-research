import Hierarchy.Scales
import Hierarchy.Weights

/-!
# Simultaneous rounding of a distribution on orders

The component search argument and its cut and scale lemmas are reused from
the weighted treedepth reduction in result 023. Its conclusion compares costs
to the distribution on each individual row. No treedepth bound is needed.
-/
namespace Hierarchy

/-- An elimination order represented by distinct natural number ranks. -/
abbrev Rank (V : Type*) := {r : V → ℕ // Function.Injective r}

/-- Cost of the canonical row at `x` for the order `r`. -/
noncomputable def score {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → ℝ) (r : Rank V) (x : V) : ℝ :=
  price c (hubs G Finset.univ r.val x)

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
      mul_le_mul_of_nonneg_left (price_mono_pos hc (hubs_restrict G (r i) x p.sub)) (hw i))
      (by norm_num)
  obtain ⟨s,inj,b⟩ := good
  exact ⟨⟨s,fun {x y} e => inj (Finset.mem_univ x) (Finset.mem_univ y) e⟩,
    fun x => b x (Finset.mem_univ x)⟩

end Hierarchy
