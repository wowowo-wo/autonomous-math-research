import Entropic.RadialFlow

namespace Entropic
open Finset Real
noncomputable section
variable {X : Type} [Fintype X]

namespace Radial

def supp (f : X → ℝ) := univ.filter fun x => f x ≠ 0

private theorem root_cs (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (mass (sqrt ∘ f))^2 ≤ ((supp f).card : ℝ) * mass f := by
  have restrict (g : X → ℝ) (hg : ∀ x, f x = 0 → g x = 0) :
      mass g = ∑ x ∈ supp f, g x := by
    symm
    apply sum_subset (subset_univ _)
    intro x hx hn
    apply hg
    simpa [supp] using hn
  rw [restrict _ (by intro x h; simp [h]), restrict f (fun _ h => h)]
  simpa [sq_sqrt,hf] using sum_mul_sq_le_sq_mul_sq (supp f) (fun _ => (1:ℝ)) (sqrt ∘ f)

private theorem root_add (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    mass (sqrt ∘ (f+g)) ≤ mass (sqrt ∘ f) + mass (sqrt ∘ g) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [Function.comp_apply,Pi.add_apply]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_sqrt (hf x),sq_sqrt (hg x),mul_nonneg (sqrt_nonneg (f x)) (sqrt_nonneg (g x))]

variable (q k : ℝ) (hq : 2 ≤ q) (hk : 1 ≤ k) (K : ℕ → X → ℝ)
  (law : ∀ i, Law (K i)) (size : ∀ i, ((supp (K i)).card : ℝ) ≤ 2*k*q^i)

include hq hk size in
theorem support_D (i : ℕ) : ((supp (D q K i)).card : ℝ) ≤ 4*k*q^i := by
  have kp : 0 ≤ k := by linarith
  induction i with
  | zero =>
    have sub : supp (D q K 0) ⊆ supp (K 0) := by
      intro x
      simp [supp,D]
    have h : ((supp (D q K 0)).card : ℝ) ≤ (supp (K 0)).card := Nat.cast_le.mpr (card_le_card sub)
    rw [pow_zero]
    have e := size 0
    rw [pow_zero] at e
    linarith
  | succ i ih =>
    classical
    have sub : supp (D q K (i+1)) ⊆ supp (K (i+1)) ∪ supp (D q K i) := by
      intro x hx
      by_contra hn
      simp [supp] at hn
      simp [supp,D,hn.1,hn.2] at hx
    have h : ((supp (D q K (i+1))).card : ℝ) ≤
        (supp (K (i+1))).card + ((supp (D q K i)).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
    have e := size (i+1)
    rw [pow_succ] at e ⊢
    linarith [mul_le_mul_of_nonneg_left hq (mul_nonneg kp (pow_nonneg (by linarith : 0 ≤ q) i))]

include hq hk law size in
theorem root_V (j : ℕ) : mass (sqrt ∘ V q K j) ≤ 20 * √(k*q^j) := by
  have qp : 0 ≤ q := by linarith
  have kp : 0 ≤ k := by linarith
  have vp (i : ℕ) (x : X) : 0 ≤ V q K i x := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact add_nonneg ih (dpos q K hq law i x)
  induction j with
  | zero => simp [V,mass]
  | succ i ih =>
    have kn := mul_nonneg kp (pow_nonneg qp i)
    have hb := (root_cs (D q K i) (dpos q K hq law i)).trans
      (mul_le_mul (support_D q k hq hk K size i) (mass_bound q K hq law i)
        (sum_nonneg fun x _ => dpos q K hq law i x) (by positivity))
    have hd : mass (sqrt ∘ D q K i) ≤ 5 * √(k*q^i) := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [hb,sq_sqrt kn,kn]
    rw [V]
    apply (root_add _ _ (vp i) (dpos q K hq law i)).trans
    apply (add_le_add ih hd).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_succ q i]
    nlinarith only [sq_sqrt kn,sq_sqrt (mul_nonneg kp (mul_nonneg (pow_nonneg qp i) qp)),
      mul_le_mul_of_nonneg_left hq kn,kn]

include hq hk law size in
theorem root_total (j : ℕ) (vp : ∀ x, 0 ≤ V q K j x) :
    (mass (sqrt ∘ (V q K j + K j)))^2 ≤ 10000*k*q^j := by
  have kn := mul_nonneg (show 0 ≤ k by linarith) (pow_nonneg (show 0 ≤ q by linarith) j)
  have e := root_cs (K j) (law j).pos
  rw [(law j).total,mul_one] at e
  have h : mass (sqrt ∘ K j) ≤ 2 * √(k*q^j) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [e,size j,sq_sqrt kn,kn]
  have hb := (root_add _ _ vp (law j).pos).trans (add_le_add (root_V q k hq hk K law size j) h)
  apply (pow_le_pow_left₀ (sum_nonneg fun x _ => sqrt_nonneg _) hb 2).trans
  nlinarith only [sq_sqrt kn,kn]

end Radial

theorem radial (Q : Kernel X) (q k : ℝ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (K : ℕ → X → ℝ) (law : ∀ i, Law (K i)) (first : Q.act (K 0) = K 1)
    (step : ∀ i x, (q+1)*Q.act (K (i+1)) x = K i x + q*K (i+2) x)
    (size : ∀ i, ((univ.filter fun x => K i x ≠ 0).card : ℝ) ≤ 2*k*q^i) (j : ℕ) :
    ∃ V, Flow Q (K 0) (K j) V ∧ |mass (V + K j) - j*(2*(q+1)/(q-1))| ≤ 20 ∧
      (mass (sqrt ∘ (V + K j)))^2 ≤ 10000*k*q^j := by
  have h := Radial.flow q K hq law Q first step j
  exact ⟨_,h,Radial.mass_error q K hq law j,Radial.root_total q k hq hk K law size j h.pos⟩

end
end Entropic
