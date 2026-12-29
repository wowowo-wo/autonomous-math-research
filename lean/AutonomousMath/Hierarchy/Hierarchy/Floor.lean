import Hierarchy.Weights

/-! Adding a uniform floor to the input weights bounds the cost of every
row returned by an oracle, even when raw price ratios are unbounded. -/
namespace Hierarchy
open Finset
variable {V P : Type*} [Fintype V] [Nonempty V]

def horizon (V : Type*) [Fintype V] := 40578 * 40579 * Fintype.card V

theorem bounded_reply (a : P → V → ℝ) (ha : ∀ p x, 0 ≤ a p x)
    (choose : ∀ w : V → ℝ, (∀ x, 0 < w x) →
      ∃ p : P, ∑ x, w x * a p x ≤ 20289 * ∑ x, w x)
    (w : V → ℝ) (hw : ∀ x, 0 < w x) :
    ∃ p, (∀ x, a p x ≤ (horizon V : ℝ) * (1 / 2)) ∧
      (∑ x, w x * a p x) ≤ 40579 * (1 / 2) * ∑ x, w x := by
  let B := ∑ x, w x
  let n := (Fintype.card V : ℝ)
  have hb : 0 < B := sum_pos (fun x _ => hw x) univ_nonempty
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let t := B / (40578 * n)
  have ht : 0 < t := div_pos hb (mul_pos (by norm_num) hn)
  have mul : t * (40578 * n) = B := div_mul_cancel₀ _ (mul_pos (by norm_num) hn).ne'
  obtain ⟨p,hp⟩ := choose (fun x => w x + t) (fun i => add_pos (hw i) ht)
  have e : (∑ x, (w x + t)) = B + n * t := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [e] at hp
  have b : (∑ x, (w x + t) * a p x) ≤ 40579 * (1 / 2) * B := by
    linarith only [hp,mul]
  refine ⟨p,fun x => ?_,(sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right ht.le) (ha p i)).trans b⟩
  have one : t * a p x ≤ (∑ i, (w i + t) * a p i) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hw x).le) (ha p x)).trans
      (single_le_sum (f := fun i => (w i + t) * a p i)
        (fun i _ => mul_nonneg (add_pos (hw i) ht).le (ha p i)) (mem_univ x))
  apply le_of_mul_le_mul_left _ ht
  have he : (horizon V : ℝ) = 40578 * 40579 * n := by norm_num [horizon,n]
  rw [he]
  linarith only [one,b,mul]

/-- A uniform list with an explicit quadratic length independent of prices. -/
theorem ratio_list (a : P → V → ℝ) (ha : ∀ p x, 0 ≤ a p x)
    (choose : ∀ w : V → ℝ, (∀ x, 0 < w x) →
      ∃ p : P, ∑ x, w x * a p x ≤ 20289 * ∑ x, w x) :
    ∃ (r : Fin (horizon V * horizon V) → P) (μ : Fin (horizon V * horizon V) → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧ ∀ x, ∑ i, μ i * a (r i) x ≤ 40580 := by
  let N := horizon V
  have hN : Fintype.card V ≤ N :=
    Nat.le_mul_of_pos_left (Fintype.card V) (by decide : 0 < 40578 * 40579)
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos.trans_le hN)
  let C := (N : ℝ) * (1/2)
  have hC : 0 < C := mul_pos hpos (by norm_num)
  let Q := {p : P // ∀ x, a p x ≤ C}
  let f (q : Q) := a q.val
  let Good (w : V → ℝ) (q : Q) := ∑ x, w x * f q x ≤ 40579 * (1/2) * ∑ x, w x
  have pick (w : V → ℝ) (hw : ∀ x, 0 < w x) : ∃ q, Good w q := by
    obtain ⟨p,hb,h⟩ := bounded_reply a ha choose w hw
    exact ⟨⟨p,hb⟩,h⟩
  obtain ⟨r, _, run, _⟩ := run_replies (fun p x => f p x / C) Good
    (fun p x => div_nonneg (ha _ _) hC.le) pick (N * N)
  have hsum := reply_bound f hN (α := 40579) (D := 1/2)
    (by norm_num) (by norm_num) hC le_rfl (fun p x => ⟨ha _ _,p.property x⟩)
    (Good := Good) (fun _ _ _ h => h) run
  have hsq : 0 < (N : ℝ)^2 := pow_pos hpos _
  refine ⟨fun i => (r i).val, fun _ => ((N : ℝ)^2)⁻¹, fun _ => (inv_pos.mpr hsq).le, ?_, ?_⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [← sq, mul_inv_cancel₀ hsq.ne']
  · intro x
    rw [← mul_sum, inv_mul_le_iff₀ hsq]
    norm_num at hsum
    exact hsum x

end Hierarchy
