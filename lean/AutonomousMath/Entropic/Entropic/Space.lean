import Entropic.Directed

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

def space : Finset (X × X) := univ.filter fun p => p.2 ∈ G.N p.1

theorem mem_space (p : X × X) : p ∈ G.space ↔ p.2 ∈ G.N p.1 := by simp [space]

theorem space_card : G.space.card = G.d * Fintype.card X := by
  calc
    _ = ∑ p : X × X, if p.2 ∈ G.N p.1 then 1 else (0:ℕ) := by
      simp [space]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [G.card,Nat.mul_comm]

def tv (f : X × X → ℝ) := (∑ p ∈ G.space, |f p - 1 / (G.space.card:ℝ)|)/2

end
end Entropic.Regular
