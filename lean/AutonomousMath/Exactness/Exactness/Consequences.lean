import Exactness.Median

namespace Exactness

variable {X I : Type} [MetricSpace X]

def Osc (p : X → Row I) (R ε : ℝ) :=
  ∀ x, ∃ e : I → ℝ, (∀ i, 0 ≤ e i) ∧
    (∀ I : Finset I, ∑ i ∈ I, e i ≤ ε) ∧
    ∀ y, dist x y ≤ R → ∀ z, dist x z ≤ R →
      ∀ i, |(p y).weight i - (p z).weight i| ≤ e i

variable {p : X → Row I} {R ε : ℝ}

theorem Osc.cover (h : Osc p R ε) (hε : ε < 1) (hR : 0 ≤ R)
    (fp : ∀ x, (p x).Finite) :
    ∀ x, ∃ i, ∀ y, dist x y ≤ R → (p y).weight i ≠ 0 := by
  intro x
  obtain ⟨e, _, he, hd⟩ := h x
  obtain ⟨I, hi⟩ := fp x
  by_contra! bad
  have le : ∑ i ∈ I, (p x).weight i ≤ ∑ i ∈ I, e i := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨y, hy, zero⟩ := bad i
    have bound := (abs_le.mp (hd x (by simpa using hR) y hy i)).2
    simpa only [zero, sub_zero] using bound
  rw [(p x).sum_eq I hi] at le
  exact hε.not_ge (le.trans (he I))

theorem Osc.near (h : Osc p R ε) (hR : 0 ≤ R) :
    ∀ x y, dist x y ≤ R → Close (p x) (p y) ε := by
  intro x y hy I
  obtain ⟨e, _, he, hd⟩ := h x
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum fun i _ =>
    (abs_le.mp (hd x (by simpa using hR) y hy i)).2).trans (he I)

end Exactness
