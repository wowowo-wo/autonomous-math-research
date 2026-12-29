import IntervalLink.RowsLower
import IntervalLink.Lower
import IntervalLink.Ultra
import IntervalLink.CutBound
import IntervalLink.Mass

/-! # Individual graph bounds and the worst case for arbitrary presentations -/
namespace IntervalLink

theorem exact_lower (n : ℕ) :
    ∃ d : Fin n → Fin n → ℝ, Metric d ∧
      ∀ E, Serves d E 1 → n * (n-1) ≤ 2 * E.card := by
  obtain ⟨d,m,f⟩ := hits_exact n
  exact ⟨d,m,fun E h => f E h.hits⟩

theorem ultra_lower (n h : ℕ) (hn : 2^h ≤ n) (q : ℝ) (hq : 1 ≤ q) :
    ∃ d : Fin n → Fin n → ℝ, Metric d ∧ Ultra d ∧
      ∀ E, Serves d E q → n*h ≤ 2 * E.card := by
  obtain ⟨d,m,u,f⟩ := hits_ultra n h hn q hq
  exact ⟨d,m,u,fun E he => f E he.hits⟩

theorem above_two {V : Type} [Fintype V] [LinearOrder V]
    (d : V → V → ℝ) (hd : Metric d) (q : ℝ) (hq : 2 < q) :
    ∃ E, Serves d E q ∧ (E.card : ℝ) ≤
      2000 * (Real.log (2 / min 1 (q-2)) / min 1 (q-2)) * Fintype.card V *
        Real.log (Fintype.card V) := by
  obtain ⟨E,he,h⟩ := large_stretch d hd (min 1 (q-2))
    (lt_min (by norm_num) (sub_pos.mpr hq)) (min_le_left _ _)
  exact ⟨E,he.mono hd (by linarith [min_le_right (1 : ℝ) (q-2)]),h⟩

namespace Linear
variable {n : ℕ} {c : ℝ}
abbrev Budget (D : Fin n → Fin n → ℝ) (K : Type) [Field K] (b : ℕ)
    (hc : 1 ≤ c) (r : ℕ) := QuotientBudget points (system D K b) hc r

theorem linear_exact (n : ℕ) :
    ∃ D : Fin n → Fin n → ℝ, Metric D ∧ ∀ (K : Type) [Field K] (b r : ℕ),
      Budget D K b (le_refl 1) r → n * (n-1) * b ≤ 2 * r := by
  obtain ⟨D,m,f⟩ := hits_exact n
  refine ⟨D,m,fun K _ b r h => ?_⟩
  obtain ⟨E,e,t⟩ := budget_hits K b m h
  rw [one_mul] at e
  exact (Nat.mul_le_mul_right b (f E e)).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ t)

theorem linear_small (hn : 3*16^4 ≤ Nat.log 2 n) :
    ∃ D : Fin n → Fin n → ℝ, Metric D ∧ ∀ {a : ℝ} (ha : 1 ≤ a), a*a ≤ 2 →
      ∀ (K : Type) [Field K] (b r : ℕ), Budget D K b ha r →
        n * Nat.log 2 n * Nat.log 2 (Nat.log 2 n) * b ≤ 33792 * r := by
  obtain ⟨D,m,f⟩ := hits_at_two hn
  refine ⟨D,m,fun _ hq K _ b r h => ?_⟩
  obtain ⟨E,e,t⟩ := budget_hits K b m h
  exact (Nat.mul_le_mul_right b (f _ hq E e)).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ t)

theorem linear_ultra (h : ℕ) (hn : 2^h ≤ n) (hc : 1 ≤ c) :
    ∃ D : Fin n → Fin n → ℝ, Metric D ∧ Ultra D ∧ ∀ (K : Type) [Field K] (b r : ℕ),
      Budget D K b hc r → n * h * b ≤ 2 * r := by
  obtain ⟨D,m,u,f⟩ := hits_ultra n h hn (c*c) (one_le_mul_of_one_le_of_one_le hc hc)
  refine ⟨D,m,u,fun K _ b r h => ?_⟩
  obtain ⟨E,e,t⟩ := budget_hits K b m h
  exact (Nat.mul_le_mul_right b (f E e)).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ t)

theorem linear_upper {D : Fin n → Fin n → ℝ} {B : ℝ} (hd : Metric D)
    (hc : 1 ≤ c) (h : ∃ E, Serves D E (c*c) ∧ (E.card : ℝ) ≤ B) :
    ∃ r : ℕ, (r : ℝ) ≤ B ∧ ∀ (K : Type) [Field K] (b : ℕ), Budget D K b hc (r*b) := by
  obtain ⟨E,hE,size⟩ := h
  exact ⟨E.card,size,fun K _ b => graph_budget K b hd hc hE⟩

end Linear
end IntervalLink
