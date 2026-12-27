import R013Construct
import R013Exception
namespace Sevens

theorem minimum {n k : Nat} (hk : 0 < k) :
    feasible n k ↔ threshold k ≤ n :=
  ⟨board_threshold hk, fun h => padding (build k hk) h⟩

theorem exact_count {n k : Nat} (hn : 0 < n) :
    feasible n k ↔ k ≤ calculate n := by
  by_cases hk : k = 0
  · subst k; exact ⟨fun _ => Nat.zero_le _, fun _ => zero_targets _⟩
  have hp : 0 < k := by omega
  exact (minimum hp).trans (calculate_iff hn hp).symm

theorem maximum (n : Nat) (hn : 0 < n) :
    feasible n (calculate n) ∧ ∀ k, feasible n k → k ≤ calculate n :=
  ⟨(exact_count hn).mpr (Nat.le_refl _),fun _ => (exact_count hn).mp⟩
#print axioms minimum
#print axioms exact_count
#print axioms maximum
end Sevens
