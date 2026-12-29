import HellyGap.Power
import HellyGap.Size

/-! Size bounds and changes of scale for the two extremal constructions. -/
namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {h k n : ℕ}

/-- A bound on every family of three indexed balls implies the metric triple test. -/
theorem three_of_fin (H : ∀ (p : Fin 3 → V) (r : Fin 3 → ℕ),
    (∀ i j, G.dist (p i) (p j) ≤ r i + r j) →
    ∃ z, ∀ i, G.dist (p i) z ≤ r i + h) : ThreeBalls G h := by
  intro x y z a b c xy xz yz
  have cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have ok : ∀ i j, G.dist (three x y z i) (three x y z j) ≤
      three a b c i + three a b c j := by
    intro i j
    rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl
    · simp
    · exact xy
    · exact xz
    · rw [SimpleGraph.dist_comm,add_comm]; exact xy
    · simp
    · exact yz
    · rw [SimpleGraph.dist_comm,add_comm]; exact xz
    · rw [SimpleGraph.dist_comm,add_comm]; exact yz
    · simp
  obtain ⟨p,hp⟩ := H _ _ ok
  exact ⟨p,hp 0,hp 1,hp 2⟩

/-- An obstruction to one exceptional ball survives passage to the square. -/
theorem square_lower [Finite V] (hg : G.Connected) (b a : ℕ)
    (x : I → V) (z : V) (pair : ∀ i j, G.dist (x i) (x j) ≤ b+b)
    (near : ∀ i, G.dist (x i) z ≤ b+a)
    (hard : ∀ h y, (∀ i, G.dist (x i) y ≤ b+h) → G.dist z y ≤ a+h → k ≤ h) :
    k / 2 ≤ hellyGap (metricPower G 2) := by
  have low : k ≤ hellyGap G := by
    obtain ⟨y,p,q⟩ := AllRadii.oneException (hellyGap_spec hg) a b x z pair near
    exact hard _ y p q
  exact (Nat.div_le_div_right low).trans (power_gap hg (show 0 < 2 by decide)).1

private theorem linear_le_exp (hk : 4 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem budget_order (hk : 4 ≤ k) :
    (k*2^k+2*k+1)^(2^k+1) ≤ 2^(2^(2*k)) := by
  have hi := linear_le_exp hk
  have base : k*2^k+2*k+1 ≤ 2^(2*k) := by
    rw [two_mul, pow_add]
    have := Nat.mul_le_mul_right (2^k) (show k+1 ≤ 2^k by omega)
    rw [Nat.succ_mul] at this
    omega
  refine (Nat.pow_le_pow_left base _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [two_mul k,pow_add]
  exact (show (k+k)*(2^k+1) ≤ 4*k*2^k by
    rw [Nat.mul_succ, Nat.add_mul,Nat.mul_assoc]
    have := Nat.mul_le_mul_left k (show 1 ≤ 2^k by omega)
    omega).trans (Nat.mul_le_mul_right _ hi)

theorem log_log_space (hn : 2 ≤ n) (hk : 2*k ≤ Nat.log 2 (Nat.log 2 n)) :
    2^(2^(2*k)) ≤ n := by
  have hl : 0 < Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (show 2^1 ≤ n from hn)
  have h₁ := (Nat.pow_le_pow_right (show 0 < 2 by decide) hk).trans
    (Nat.pow_log_le_self 2 hl.ne')
  exact (Nat.pow_le_pow_right (by decide) h₁).trans (Nat.pow_log_le_self 2 (by omega))

end HellyGap
