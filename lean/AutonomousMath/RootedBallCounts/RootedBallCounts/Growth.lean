import RootedBallCounts.Graphs

namespace RootedBallCounts
namespace Peeling
open SimpleGraph Finset Graphs
noncomputable section
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {p : V} {S : Finset V} {R a : ℕ}

/-- Closed balls taken in a residual graph, which can be disconnected. -/
def patch (G : SimpleGraph V) (p : V) (S : Finset V) : ℕ → Finset V
  | 0 => {p}
  | t+1 => S.filter fun x => x ∈ patch G p S t ∨ ∃ y ∈ patch G p S t, G.Adj y x

theorem patch_subset (hp : p ∈ S) (t : ℕ) : patch G p S t ⊆ S := by
  cases t with
  | zero => simpa [patch] using hp
  | succ t => exact filter_subset _ _

theorem patch_mono (hp : p ∈ S) (t : ℕ) :
    patch G p S t ⊆ patch G p S (t+1) :=
  fun _ hx => mem_filter.mpr ⟨patch_subset hp t hx,Or.inl hx⟩

theorem center_mem (hp : p ∈ S) (t : ℕ) : p ∈ patch G p S t := by
  induction t with
  | zero => simp [patch]
  | succ t ih => exact patch_mono hp t ih

theorem patch_inside (conn : G.Connected) (t : ℕ) :
    ∀ x ∈ patch G p S t, G.dist p x ≤ t := by
  induction t with
  | zero =>
    intro x hx
    rw [patch,mem_singleton] at hx
    rw [hx,dist_self]
  | succ t ih =>
    intro x hx
    rcases (mem_filter.mp hx).2 with h | ⟨y,hy,edge⟩
    · exact Nat.le_succ_of_le (ih x h)
    · exact conn.dist_triangle.trans
        (Nat.add_le_add (ih y hy) (le_of_eq (dist_eq_one_iff_adj.mpr edge)))

theorem slow_layer (G : SimpleGraph V) (hp : p ∈ S) (hr : 1 ≤ R) (size : S.card ≤ a^R) :
    ∃ t < R, (patch G p S (t+1)).card ≤ a * (patch G p S t).card := by
  by_contra! bad
  have low (i : ℕ) (hi : i ≤ R) : a^i ≤ (patch G p S i).card := by
    induction i with
    | zero => simp [patch]
    | succ i ih =>
      rw [pow_succ', Nat.mul_comm a]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans
        (by rw [Nat.mul_comm]; exact (bad i hi).le)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  have step := bad t (by omega)
  have h := (card_le_card (patch_subset (G := G) hp (t+1))).trans size
  rw [pow_succ'] at h
  exact (Nat.not_lt_of_le (h.trans (Nat.mul_le_mul_left a (low t (by omega))))) step

end
end Peeling
end RootedBallCounts
