import FlowConstruct
import Mathlib.Data.Fintype.Option

/-! Retain a component index when the input graph is disconnected. -/
noncomputable section
namespace FlowLift
open Finset
variable {A V E S I J : Type} {G : Graph A V E}
variable [Fintype S] [Fintype J] [DecidableEq J]
variable (P : Plan G S) (c : V → J)

def tagged : Plan G (J × S) where
  t a := (c (G.label a), P.t a)
  inj _ _ h := P.inj (congrArg Prod.snd h)
  μ x s := if s.1 = c x then P.μ x s.2 else 0
  mass v := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    simp [P.mass]
  nonneg x s := by split <;> simp [P.nonneg]
  fixed a f := by
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [sum_comm]
    simp
    exact P.fixed a (fun s => f (c (G.label a), s))
  γ e s t := if s.1 = c (G.src e) ∧ t.1 = c (G.dst e) then P.γ e s.2 t.2 else 0
  nn e s t := by split <;> simp [P.nn]
  row e s := by
    by_cases h : s.1 = c (G.src e)
    · simp only [Fintype.sum_prod_type, h, true_and, ite_true]
      rw [sum_comm]
      simp [P.row]
    · simp [h]
  col e t := by
    by_cases h : t.1 = c (G.dst e)
    · simp only [Fintype.sum_prod_type, h, and_true, ite_true]
      rw [sum_comm]
      simp [P.col]
    · simp [h]

theorem tagSum (e : E) (f : J × S → J × S → ℝ) :
    (∑ s, ∑ t, (tagged P c).γ e s t * f s t) =
      ∑ x, ∑ y, P.γ e x y * f (c (G.src e),x) (c (G.dst e),y) := by
  simp only [tagged, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (c (G.src e)) (mem_univ _) (fun i _ hi => by simp [hi])]
  rw [sum_comm]
  simp

def reindex {X Y : Type} (r : PM Y) (f : X → Y) : PM X where
  d x y := r.d (f x) (f y)
  diag _ := r.diag _
  nn _ _ := r.nn _ _
  symm _ _ := r.symm _ _
  tri _ _ _ := r.tri _ _ _

def discretePM (J : Type) [DecidableEq J] : PM J where
  d a b := if a = b then 0 else 1
  nn _ _ := by split <;> simp
  diag _ := by simp
  symm _ _ := by simp [eq_comm]
  tri x y z := by split_ifs <;> norm_num; grind

variable [Fintype E] [Fintype A]

theorem drop_tag (y : A → A → ℝ) (h : passes (realize (tagged P c)) y) :
    passes (realize P) y := by
  intro r
  have hr := h (reindex r Prod.snd)
  rw [cost_id] at hr ⊢
  simp_rw [tagSum] at hr
  exact hr

theorem no_cross (hc : ∀ e, 0 < G.cap e → c (G.src e) = c (G.dst e))
    (y : A → A → ℝ) (hy : ∀ a b, 0 ≤ y a b) (h : passes (realize (tagged P c)) y)
    (a b : A) (hab : c (G.label a) ≠ c (G.label b)) : y a b = 0 := by
  let r := reindex (discretePM J) (Prod.fst : J × S → J)
  have hzero : cost (realize (tagged P c)) r = 0 := by
    rw [cost_id]
    refine sum_eq_zero fun e _ => ?_
    rcases (G.nn e).eq_or_lt with he|he
    · rw [← he, zero_mul]
    rw [tagSum]
    simp [r, reindex, discretePM, hc e he]
  let f := fun a b => y a b * r.d ((tagged P c).t a) ((tagged P c).t b)
  have hn (a b) : 0 ≤ f a b := mul_nonneg (hy _ _) (r.nn _ _)
  have hle : f a b ≤ bill (realize (tagged P c)) y r :=
    calc
      _ ≤ ∑ j, f a j := single_le_sum (fun i _ => hn a i) (mem_univ b)
      _ ≤ ∑ i, ∑ j, f i j :=
        single_le_sum (fun i _ => sum_nonneg fun j _ => hn i j) (mem_univ a)
  have he := (hle.trans (h r)).trans_eq hzero
  exact le_antisymm (by simpa [f, tagged, r, reindex, discretePM, hab] using he) (hy a b)

theorem transfer {E₀ : Type} [Fintype E₀] (ρ : I → PM V) (σ : I → PM S)
    (ε : ℝ) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (G₀ : Graph A V E₀) (h₀ : G₀.label = G.label)
    (hs : sufficient G₀ ρ (ε / 3))
    (hcost : ∀ i, cost G (ρ i) ≤ 1)
    (hterm : ∀ i a b, (σ i).d (P.t a) (P.t b) =
      (ρ i).d (G.label a) (G.label b))
    (ht : ∀ i e, (∑ s, ∑ t, P.γ e s t * (σ i).d s t) ≤
      (1 + ε / 3) * (ρ i).d (G.src e) (G.dst e))
    (y : A → A → ℝ) (hy : ∀ a b, 0 ≤ y a b) (hr : passes (realize P) y) :
    passes G₀ (fun a b => (1 + ε)⁻¹ * y a b) := by
  have hp : 0 < 1 + ε / 3 := by linarith
  have htest (i : I) : bill G₀ (fun a b => (1 + ε / 3)⁻¹ * y a b) (ρ i) ≤ 1 := by
    rw [bill_scale, inv_mul_le_iff₀ hp, mul_one]
    have h := (hr (σ i)).trans
      (projected_cost P (ρ i) (σ i) (ε / 3) (by linarith) (hcost i) (ht i))
    simpa only [bill, realize, hterm, h₀] using h
  intro r
  have h := hs _ (fun a b => mul_nonneg (inv_nonneg.mpr hp.le) (hy a b)) htest r
  rw [bill_scale, inv_mul_le_iff₀ hp, ← mul_assoc] at h
  rw [bill_scale, inv_mul_le_iff₀ (show 0 < 1 + ε by linarith)]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (cost_nn G₀ r))


#print axioms no_cross
#print axioms transfer
end FlowLift
