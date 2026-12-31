import RootedBallCounts.Fragments
import RootedBallCounts.Small

namespace RootedBallCounts
namespace Peeling
open SimpleGraph Finset Graphs Encoding Real
noncomputable section
open scoped Classical

variable {V D X : Type} {W : D → Type}
variable [Fintype V] [Fintype D] [Fintype X] [∀ d, Fintype (W d)] {R a : ℕ}

/-- The alphabet records a center, an ambient label, a chart, and a
position in that chart. -/
theorem power_bound (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (K : ∀ d, SimpleGraph (W d)) (root : ∀ d, W d)
    (list : Fintype.card D ≤ Fintype.card V)
    (size : ∀ d, Fintype.card (W d) ≤ Fintype.card V)
    (allowed : ∀ i, Allowed K root R (E i))
    (pos : 1 ≤ R) (cap : Fintype.card V ≤ a^R) :
    Fintype.card X ≤ (Fintype.card V ^ 4 + 1)^(a * Fintype.card V) := by
  have get (i : X) := peel (allowed i) (conn i) pos univ
    (show (univ : Finset V).card ≤ a^R by simpa using cap)
  choose L bound _ dec using get
  choose f hf using fun i => pack some (L i)
    (show (L i).card ≤ a * Fintype.card V by simpa using bound i)
    (fun p _ => ⟨p,rfl⟩)
  have inj : Function.Injective f := by
    intro i j eq
    have e : L i = L j := by
      ext u
      rw [← hf,← hf,eq]
    apply distinct
    refine ⟨⟨Equiv.refl _,fun {x y} => ?_⟩⟩
    change (E j).Adj x y ↔ (E i).Adj x y
    have d := dec i x y
    rw [e] at d
    simpa using (dec j x y).symm.trans d
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] at count
  have alpha : Fintype.card (Σ d, W d) ≤ Fintype.card V * Fintype.card V := by
    rw [Fintype.card_sigma]
    have b := sum_le_sum (s := univ) (fun d _ => size d)
    rw [sum_const,smul_eq_mul,card_univ] at b
    exact b.trans (Nat.mul_le_mul_right _ list)
  apply count.trans
  refine Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _
  unfold Token
  rw [Fintype.card_prod,Fintype.card_prod]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ alpha)).trans (by ring_nf; exact le_rfl)

theorem power_log {n R F : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ R)
    (h : ∀ a : ℕ, n ≤ a^R → F ≤ (n^4 + 1)^(a*n)) :
    log (max 1 (F:ℝ)) ≤ 10 * n * exp (log n / R) * log n := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have r : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have np : (0:ℝ) < n := by linarith
  let c := exp (log n / R)
  have lb : 1 ≤ c := Real.one_le_exp_iff.mpr
    (div_nonneg (log_nonneg (by linarith)) r.le)
  have root : (n:ℝ) = c^R := by
    unfold c
    rw [← exp_nat_mul,mul_div_cancel₀ _ r.ne',exp_log np]
  have cap : n ≤ ⌈c⌉₊^R := by
    exact_mod_cast (show (n:ℝ) ≤ (⌈c⌉₊:ℝ)^R from
      root.trans_le (pow_le_pow_left₀ (by linarith) (Nat.le_ceil c) R))
  have a : (⌈c⌉₊:ℝ) ≤ 2*c := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ c)]
  have large : (n:ℝ)^4+1 ≤ (n:ℝ)^5 := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (n := 4) (show (1:ℝ) ≤ n by linarith),
      mul_le_mul_of_nonneg_left n2 (pow_nonneg np.le 4)]
  have le : (F:ℝ) ≤ ((n:ℝ)^4+1)^(⌈c⌉₊*n) := by exact_mod_cast h _ cap
  have le' := le.trans (pow_le_pow_left₀ (by positivity) large _)
  have logle := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) F))
    (max_le (one_le_pow₀ (one_le_pow₀ (by linarith))) le')
  rw [log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat] at logle
  have t := mul_le_mul_of_nonneg_right a
    (mul_nonneg np.le (log_nonneg (show (1:ℝ) ≤ n by linarith)))
  change _ ≤ 10 * n * c * log n
  linarith only [t,logle]

end
end Peeling
end RootedBallCounts
