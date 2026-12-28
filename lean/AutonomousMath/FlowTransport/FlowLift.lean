import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

/-! Edge transport and metric tests. Each undirected edge has an arbitrary
orientation. Parallel edges add, and loops cost zero. -/
noncomputable section
namespace FlowLift

open Finset
variable {A V S E I : Type}

structure PM (X : Type) where
  d : X → X → ℝ
  nn : ∀ u v, 0 ≤ d u v
  diag : ∀ u, d u u = 0
  symm : ∀ u v, d u v = d v u
  tri : ∀ u v w, d u w ≤ d u v + d v w

theorem PM.reverse (r : PM S) (s t w : S) : |r.d s w - r.d t w| ≤ r.d s t := by
  have h := r.tri t s w
  rw [r.symm t s] at h
  exact abs_le.mpr ⟨by linarith, by linarith [r.tri s t w]⟩

structure Graph (A V E : Type) where
  label : A → V
  src : E → V
  dst : E → V
  cap : E → ℝ
  nn : ∀ e, 0 ≤ cap e

variable [Fintype S]

def mean (μ : V → S → ℝ) (r : PM S) (v : V) (w : S) : ℝ :=
  ∑ s, μ v s * r.d s w

structure Plan (G : Graph A V E) (S : Type) [Fintype S] where
  t : A → S
  inj : Function.Injective t
  μ : V → S → ℝ
  mass : ∀ v, ∑ s, μ v s = 1
  nonneg : ∀ v s, 0 ≤ μ v s
  fixed : ∀ a (f : S → ℝ), ∑ s, μ (G.label a) s * f s = f (t a)
  γ : E → S → S → ℝ
  nn : ∀ e s t, 0 ≤ γ e s t
  row : ∀ e s, ∑ t, γ e s t = μ (G.src e) s
  col : ∀ e t, ∑ s, γ e s t = μ (G.dst e) t

variable {G : Graph A V E} (P : Plan G S)
variable [Nonempty S]

/-- Supremum of differences of expected distances to a single state.
This avoids having to choose optimal couplings for arbitrary pairs. -/
def pull (μ : V → S → ℝ) (r : PM S) : PM V where
  d u v := univ.sup' univ_nonempty fun w => |mean μ r u w - mean μ r v w|
  nn u v := by
    obtain ⟨w⟩ := ‹Nonempty S›
    exact le_sup'_of_le _ (mem_univ w) (abs_nonneg _)
  diag u := by simp
  symm u v := by simp only [abs_sub_comm (mean μ r u _) (mean μ r v _)]
  tri u v z := by
    apply sup'_le
    intro w hw
    exact (abs_sub_le (mean μ r u w) (mean μ r v w) (mean μ r z w)).trans
      (add_le_add (le_sup' (fun x => |mean μ r u x - mean μ r v x|) hw)
        (le_sup' (fun x => |mean μ r v x - mean μ r z x|) hw))

theorem on_terminals (r : PM S) (a b : A) :
    (pull P.μ r).d (G.label a) (G.label b) = r.d (P.t a) (P.t b) := by
  simp only [pull, mean, P.fixed]
  apply le_antisymm
  · exact sup'_le _ _ fun w _ => r.reverse _ _ w
  · apply le_sup'_of_le _ (mem_univ (P.t b))
    simp [r.diag, abs_of_nonneg (r.nn _ _)]

theorem on_edge (r : PM S) (e : E) :
    (pull P.μ r).d (G.src e) (G.dst e) ≤
      ∑ s, ∑ t, P.γ e s t * r.d s t := by
  refine sup'_le univ_nonempty _ ?_
  intro w _
  have h₁ : mean P.μ r (G.src e) w = ∑ s, ∑ t, P.γ e s t * r.d s w := by
    simp only [mean, ← sum_mul, P.row]
  have h₂ : mean P.μ r (G.dst e) w = ∑ s, ∑ t, P.γ e s t * r.d t w := by
    rw [sum_comm]
    simp only [mean, ← sum_mul, P.col]
  rw [h₁, h₂, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (P.nn e s t)]
  exact mul_le_mul_of_nonneg_left (r.reverse _ _ _) (P.nn e s t)

variable [Fintype E]

/-- Oriented representation. The undirected capacity of a pair is the
sum of its two entries. -/
def realize : Graph A S (S × S) where
  label := P.t
  src := Prod.fst
  dst := Prod.snd
  cap st := ∑ e, G.cap e * P.γ e st.1 st.2
  nn _st := sum_nonneg fun e _ => mul_nonneg (G.nn e) (P.nn _ _ _)

def cost (g : Graph A V E) (r : PM V) : ℝ :=
  ∑ e, g.cap e * r.d (g.src e) (g.dst e)

omit [Nonempty S] in
theorem cost_id (r : PM S) :
    cost (realize P) r = ∑ e, G.cap e * ∑ s, ∑ t, P.γ e s t * r.d s t := by
  simp only [cost, realize, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type, mul_sum]

variable [Fintype A]
def bill (g : Graph A V E) (y : A → A → ℝ) (r : PM V) : ℝ :=
  ∑ a, ∑ b, y a b * r.d (g.label a) (g.label b)

def passes (g : Graph A V E) (y : A → A → ℝ) : Prop :=
  ∀ r : PM V, bill g y r ≤ cost g r

theorem forward (y : A → A → ℝ) (hy : passes G y) :
    passes (realize P) y := by
  intro r
  have h := hy (pull P.μ r)
  simp only [bill, on_terminals] at h
  rw [cost_id]
  exact h.trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (on_edge P r e) (G.nn e))


/-- Every demand passing the finite family satisfies all metric inequalities
with the specified slack. -/
def sufficient (G : Graph A V E) (ρ : I → PM V) (η : ℝ) : Prop :=
  ∀ y : A → A → ℝ, (∀ a b, 0 ≤ y a b) → (∀ i, bill G y (ρ i) ≤ 1) →
    ∀ r, bill G y r ≤ (1 + η) * cost G r

omit [Fintype A] in
theorem cost_nn (G : Graph A V E) (r : PM V) : 0 ≤ cost G r :=
  sum_nonneg fun _ _ => mul_nonneg (G.nn _) (r.nn _ _)

omit [Fintype E] in
theorem bill_scale (G : Graph A V E) (y : A → A → ℝ) (r : PM V) (c : ℝ) :
    bill G (fun a b => c * y a b) r = c * bill G y r := by
  simp only [bill, mul_sum, mul_assoc]

omit [Nonempty S] [Fintype A] in
theorem projected_cost (ρ : PM V) (σ : PM S) (η : ℝ) (hη : 0 ≤ η)
    (hcost : cost G ρ ≤ 1)
    (ht : ∀ e, (∑ s, ∑ t, P.γ e s t * σ.d s t) ≤
      (1 + η) * ρ.d (G.src e) (G.dst e)) :
    cost (realize P) σ ≤ 1 + η := by
  rw [cost_id]
  calc
    _ ≤ ∑ e, G.cap e * ((1 + η) * ρ.d (G.src e) (G.dst e)) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ht e) (G.nn e)
    _ = (1 + η) * cost G ρ := by
      simp only [cost, mul_sum, mul_left_comm (1 + η)]
    _ ≤ 1 + η := mul_le_of_le_one_right (by linarith) hcost

omit [Nonempty S] in
theorem backward (ρ : I → PM V) (σ : I → PM S)
    (ε : ℝ) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (hs : sufficient G ρ (ε / 3))
    (hcost : ∀ i, cost G (ρ i) ≤ 1)
    (hterm : ∀ i a b, (σ i).d (P.t a) (P.t b) =
      (ρ i).d (G.label a) (G.label b))
    (ht : ∀ i e, (∑ s, ∑ t, P.γ e s t * (σ i).d s t) ≤
      (1 + ε / 3) * (ρ i).d (G.src e) (G.dst e))
    (y : A → A → ℝ) (hy : ∀ a b, 0 ≤ y a b) (hr : passes (realize P) y) :
    passes G (fun a b => (1 + ε)⁻¹ * y a b) := by
  have hp : 0 < 1 + ε / 3 := by linarith
  have htest (i : I) : bill G (fun a b => (1 + ε / 3)⁻¹ * y a b) (ρ i) ≤ 1 := by
    rw [bill_scale, inv_mul_le_iff₀ hp, mul_one]
    have h := (hr (σ i)).trans
      (projected_cost P (ρ i) (σ i) (ε / 3) (by linarith) (hcost i) (ht i))
    simpa only [bill, realize, hterm] using h
  intro r
  have h := hs _ (fun a b => mul_nonneg (inv_nonneg.mpr hp.le) (hy a b)) htest r
  rw [bill_scale, inv_mul_le_iff₀ hp, ← mul_assoc] at h
  rw [bill_scale, inv_mul_le_iff₀ (show 0 < 1 + ε by linarith)]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (cost_nn G r))

#print axioms forward
#print axioms backward
end FlowLift
