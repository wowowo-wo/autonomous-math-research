import HellyGap.WitnessBounds
import HellyGap.ManyUpper
import HellyGap.ExceptionalPacking

/-! Error one after taking a graph square. -/
namespace HellyGap.Many

variable {k n r : ℕ}

def square (k : ℕ) := metricPower (graph k) 2

theorem square_tests (hk : 2 ≤ k) :
    (square k).Connected ∧ EqualRadius (square k) 1 ∧ ThreeBalls (square k) 1 ∧
      ∀ a b, a ≤ b → ExceptionalAt (square k) a b 1 := by
  have c := connected hk
  refine ⟨power_connected c (by decide),power_equal c (by decide) (equal hk),?_,?_⟩
  · apply power_three c (by decide)
    exact three_of_fin (few hk (s := 1) (by decide))
  · intro a b hab
    exact power_exception c (by decide) (smaller hk (Nat.mul_le_mul_left 2 hab))

/-- At most 4^s balls can all be tested with unit error after taking
the (s+1)-st power. -/
theorem bounded_size (hk : 2 ≤ k) (s : ℕ) {I : Type} [Fintype I]
    (h : Fintype.card I ≤ 4^s) (p : I → Vertex k) (r : I → ℕ)
    (compat : ∀ i j, (metricPower (graph k) (s+1)).dist (p i) (p j) ≤ r i + r j) :
    ∃ z, ∀ i, (metricPower (graph k) (s+1)).dist (p i) z ≤ r i+1 := by
  have c := connected hk
  obtain ⟨z,hz⟩ := few hk h p (fun i => (s+1)*r i) fun i j => by
    rw [← mul_add]
    exact (power_dist c (Nat.succ_pos s) _ _).mp (compat i j)
  refine ⟨z, fun i => (power_dist c (Nat.succ_pos s) _ _).mpr ?_⟩
  rw [mul_add,mul_one]
  exact hz i

theorem small_exception (hk : 2 ≤ k) {s a b : ℕ} (hs : 1 ≤ s) (le : a ≤ b) :
    ExceptionalAt (metricPower (graph k) (s+1)) a b 1 := by
  apply power_exception (connected hk) (Nat.succ_pos _)
  intro I x z pair near
  obtain ⟨p,hp,hz⟩ := smaller hk (Nat.mul_le_mul_left _ le) x z pair near
  rw [mul_one]
  exact ⟨p,fun i => (hp i).trans (by omega),hz.trans (by omega)⟩

/-- The square incurs no change in the vertex count. -/
theorem square_order (hn : 2 ≤ n) (hk : 4 ≤ k) (b : 2*k ≤ Nat.log 2 (Nat.log 2 n)) :
    Nat.card (Vertex k) ≤ n :=
  (order_le k).trans ((budget_order hk).trans (log_log_space hn b))

end HellyGap.Many
