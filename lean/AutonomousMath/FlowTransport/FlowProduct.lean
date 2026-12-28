import FlowLift
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent terminal distributions and edge couplings for a family of tests. -/
noncomputable section
namespace FlowLift

open Finset
variable {A V E I : Type} {G : Graph A V E}

/-- A single factor need not separate distinct terminals. -/
structure Factor (G : Graph A V E) (S : Type) [Fintype S] where
  t : A → S
  μ : V → S → ℝ
  mass : ∀ v, ∑ s, μ v s = 1
  nonneg : ∀ v s, 0 ≤ μ v s
  atom : ∀ a s, s ≠ t a → μ (G.label a) s = 0
  γ : E → S → S → ℝ
  nn : ∀ e s t, 0 ≤ γ e s t
  row : ∀ e s, ∑ t, γ e s t = μ (G.src e) s
  col : ∀ e t, ∑ s, γ e s t = μ (G.dst e) t

variable [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, Fintype (S i)]

theorem prod_mass (p : ∀ i, S i → ℝ) (h : ∀ i, ∑ s, p i s = 1) :
    ∑ x : ∀ i, S i, ∏ i, p i (x i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [h]

theorem proj_sum (p : ∀ i, S i → ℝ) (i : I) (f : S i → ℝ) :
    (∑ x : ∀ j, S j, (∏ j, p j (x j)) * f (x i)) =
    (∏ j ∈ univ.erase i, ∑ s, p j s) * ∑ s, p i s * f s := by
  let q : ∀ j, S j → ℝ := Function.update p i (fun s => p i s * f s)
  have he (x : ∀ j, S j) :
      (∏ j, p j (x j)) * f (x i) = ∏ j, q j (x j) := by
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ (fun j => q j (x j))
      (mem_univ i), mul_assoc]
    congr 1
    · exact prod_congr rfl fun j hj => by simp [q, (mem_erase.mp hj).1]
    · simp [q]
  simp_rw [he]
  rw [← Fintype.prod_sum, ← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [q, (mem_erase.mp hj).1]
  · simp [q]

variable (F : ∀ i, Factor G (S i))

def productPlan (h : Function.Injective (fun a i => (F i).t a)) :
    Plan G (∀ i, S i) where
  t a i := (F i).t a
  inj := h
  μ v x := ∏ i, (F i).μ v (x i)
  mass v := prod_mass (fun i => (F i).μ v) (fun i => (F i).mass v)
  nonneg v x := prod_nonneg fun i _ => (F i).nonneg v (x i)
  fixed a f := by
    classical
    have hz (x : ∀ i, S i) (_ : x ∈ univ) (hne : x ≠ fun i => (F i).t a) :
        (∏ i, (F i).μ (G.label a) (x i)) = 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact prod_eq_zero (mem_univ i) ((F i).atom a _ hi)
    have hm := prod_mass (fun i => (F i).μ (G.label a)) (fun i => (F i).mass (G.label a))
    rw [sum_eq_single_of_mem _ (mem_univ _) hz] at hm
    rw [sum_eq_single_of_mem (fun i => (F i).t a) (mem_univ _) (fun x hx h => by
      rw [hz x hx h, zero_mul]), hm, one_mul]
  γ e x y := ∏ i, (F i).γ e (x i) (y i)
  nn e x y := prod_nonneg fun i _ => (F i).nn e _ _
  row e x := by
    rw [← Fintype.prod_sum (fun i => (F i).γ e (x i))]
    simp only [Factor.row]
  col e y := by
    rw [← Fintype.prod_sum (fun i s => (F i).γ e s (y i))]
    simp only [Factor.col]

/-- Coordinate costs of the product coupling are exactly marginal costs. -/
theorem projected (h : Function.Injective (fun a i => (F i).t a))
    (i : I) (e : E) (f : S i → S i → ℝ) :
    (∑ x, ∑ y, (productPlan F h).γ e x y * f (x i) (y i)) =
      ∑ s, ∑ t, (F i).γ e s t * f s t := by
  let p : ∀ j, S j × S j → ℝ := fun j z => (F j).γ e z.1 z.2
  have hm (j : I) : ∑ z, p j z = 1 := by
    simp only [Fintype.sum_prod_type, p, Factor.row, Factor.mass]
  let eqv : ((∀ j, S j) × (∀ j, S j)) ≃ (∀ j, S j × S j) :=
    ⟨fun z j => (z.1 j, z.2 j), fun z => (fun j => (z j).1, fun j => (z j).2),
     fun _ => rfl, fun _ => rfl⟩
  have hp := proj_sum p i (fun z => f z.1 z.2)
  simp only [hm, prod_const_one, one_mul] at hp
  rw [← Equiv.sum_comp eqv] at hp
  simpa only [Fintype.sum_prod_type, p, eqv, Equiv.coe_fn_mk, productPlan] using hp

def projection (i : I) (σ : PM (S i)) : PM (∀ j, S j) where
  d x y := σ.d (x i) (y i)
  nn x y := σ.nn (x i) (y i)
  diag x := σ.diag (x i)
  symm x y := σ.symm (x i) (y i)
  tri x y z := σ.tri (x i) (y i) (z i)

variable [Fintype E] [Fintype A] [Nonempty A]

/-- The two inclusions in the metric formulation, with an explicit count of
the output vertices. The inputs are individual transports and a test family. -/
theorem product_quality
    (ρ : I → PM V) (σ : ∀ i, PM (S i)) (ε : ℝ) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (hs : sufficient G ρ (ε / 3))
    (hcost : ∀ i, cost G (ρ i) ≤ 1)
    (hsep : ∀ a b : A, a ≠ b → ∃ i, 0 < (ρ i).d (G.label a) (G.label b))
    (hterm : ∀ i a b, (σ i).d ((F i).t a) ((F i).t b) =
      (ρ i).d (G.label a) (G.label b))
    (ht : ∀ i e, (∑ s, ∑ t, (F i).γ e s t * (σ i).d s t) ≤
      (1 + ε / 3) * (ρ i).d (G.src e) (G.dst e)) :
    ∃ H : Graph A (∀ i, S i) ((∀ i, S i) × (∀ i, S i)),
      Function.Injective H.label ∧
      Fintype.card (∀ i, S i) = (∏ i, Fintype.card (S i)) ∧
      (∀ y, passes G y → passes H y) ∧
      (∀ y, (∀ a b, 0 ≤ y a b) → passes H y →
        passes G (fun a b => (1 + ε)⁻¹ * y a b)) := by
  have hi : Function.Injective (fun a i => (F i).t a) := by
    intro a b hab
    by_contra h
    obtain ⟨i, hpos⟩ := hsep a b h
    have he : (F i).t a = (F i).t b := congrFun hab i
    rw [← hterm, he, (σ i).diag] at hpos
    exact (lt_irrefl _ hpos)
  have : Nonempty (∀ i, S i) :=
    ⟨fun i => (F i).t (Classical.arbitrary A)⟩
  refine ⟨realize (productPlan F hi), hi, Fintype.card_pi, forward _,
    backward _ ρ (fun i => projection i (σ i)) ε hε h₁ hs hcost hterm ?_⟩
  intro i e
  exact (projected F hi i e (σ i).d).trans_le (ht i e)

#print axioms product_quality
end FlowLift
