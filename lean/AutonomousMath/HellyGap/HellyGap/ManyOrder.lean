import HellyGap.ManyLower
import HellyGap.ManyScale

/-! The double logarithm is necessary even with small-subfamily tests. -/
namespace HellyGap.Many

variable {k n s : ℕ}

theorem square_gap (hk : 2 ≤ k) (he : Even k) :
    k/4 ≤ hellyGap (square k) := by
  obtain ⟨p,z,pair,near,h⟩ := hard hk he
  exact (Nat.div_div_eq_div_mul k 2 2).symm.le.trans
    (square_lower (connected hk) _ _ p z pair near h)

/-- An explicit lower bound as a function of the order, at error one
on all triples and all families with at most one smaller ball. -/
theorem lower_order (hn : 2 ≤ n) (hl : 8 ≤ Nat.log 2 (Nat.log 2 n)) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ Nat.card V ≤ n ∧
      EqualRadius G 1 ∧ ThreeBalls G 1 ∧
      (∀ a b, a ≤ b → ExceptionalAt G a b 1) ∧
      Nat.log 2 (Nat.log 2 n) / 8 ≤ hellyGap G := by
  let k := 4*(Nat.log 2 (Nat.log 2 n) / 8)
  have hk : 4 ≤ k := by omega
  obtain ⟨c,e,t,j⟩ := square_tests (show 2 ≤ k by omega)
  refine ⟨Vertex k,inferInstance,square k,c,square_order hn hk (by omega),e,t,j,?_⟩
  have even : Even k := ⟨k/2,by omega⟩
  exact (show Nat.log 2 (Nat.log 2 n) / 8 ≤ k/4 by omega).trans
    (square_gap (by omega) even)

/-- No fixed bound on the number of balls suffices, even in combination
with every family having a single smaller exception. -/
theorem bounded_size_fails (s h : ℕ) (hs : 1 ≤ s) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧
      (∀ a b, a ≤ b → ExceptionalAt G a b 1) ∧
      (∀ {I : Type} [Fintype I], Fintype.card I ≤ 4^s →
        ∀ (x : I → V) (r : I → ℕ), (∀ i j, G.dist (x i) (x j) ≤ r i + r j) →
          ∃ p, ∀ i, G.dist (x i) p ≤ r i+1) ∧ h < hellyGap G := by
  let k := 2*((s+1)*(h+1))
  have pos : 0 < (s+1)*(h+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hk : 2 ≤ k := by omega
  refine ⟨Vertex k,inferInstance,metricPower (graph k) (s+1),
    power_connected (connected hk) (Nat.succ_pos _),fun _ _ => small_exception hk hs,
    fun {_} [_] => bounded_size hk s,?_⟩
  obtain ⟨x,z,pair,near,harder⟩ := hard hk (show Even k from ⟨k/2,by omega⟩)
  have h₁ : k/2 ≤ hellyGap (graph k) := by
    obtain ⟨y,hp,hz⟩ := AllRadii.oneException (hellyGap_spec (connected hk)) _ _ x z pair near
    exact harder _ y hp hz
  have h₂ : h+1 ≤ hellyGap (graph k) / (s+1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    exact (show (s+1)*(h+1) ≤ k/2 by omega).trans h₁
  exact h₂.trans (power_gap (connected hk) (Nat.succ_pos s)).1

end HellyGap.Many
