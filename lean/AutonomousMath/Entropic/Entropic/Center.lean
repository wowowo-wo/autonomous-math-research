import Entropic.Space
namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X) {f : X × X → ℝ}

def center (f : X × X → ℝ) (p : X × X) :=
  if p ∈ G.space then f p - mass f / G.space.card else 0

theorem center_legal (f : X × X → ℝ) : G.Legal (G.center f) := by
  intro x y hn
  simp [center,G.mem_space,hn]

theorem sum_legal (h : G.Legal f) : ∑ p ∈ G.space, f p = mass f := by
  exact sum_subset (subset_univ _) fun p _ hn => h _ _ (mt (G.mem_space p).mpr hn)

theorem sq_legal (h : G.Legal f) : ∑ p ∈ G.space, (f p)^2 = ip f f := by
  simp only [sq,ip]
  apply sum_subset (subset_univ _)
  intro p _ hn
  rw [show f p = 0 from h _ _ (mt (G.mem_space p).mpr hn),zero_mul]

theorem center_zero (hs : G.space.Nonempty) (h : G.Legal f) : mass (G.center f) = 0 := by
  have hn : 0 < (G.space.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [← G.sum_legal (G.center_legal f)]
  simp only [center,← sum_filter]
  simp [sum_sub_distrib,G.sum_legal h,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']

theorem center_sq (f : X × X → ℝ) : ip (G.center f) (G.center f) =
    ∑ p ∈ G.space, (f p - mass f/G.space.card)^2 := by
  rw [← G.sq_legal (G.center_legal f)]
  exact sum_congr rfl fun p hp => by simp [center,hp]

theorem center_le (hs : G.space.Nonempty) (h : G.Legal f) :
    ip (G.center f) (G.center f) ≤ ip f f := by
  have hn : 0 < (G.space.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [G.center_sq,← G.sq_legal h]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    G.sum_legal h,sum_const,nsmul_eq_mul]
  field_simp
  nlinarith [mul_nonneg hn.le (sq_nonneg (mass f))]

theorem move_centered (h : G.Legal f) : G.move (G.center f) = G.center (G.move f) := by
  ext ⟨x,y⟩
  by_cases hy : y ∈ G.N x
  · simp only [center,G.mem_space,ite_eq_left hy,G.move_mass h,move]
    rw [sum_congr (s₂ := (G.N x).erase y) (g := fun z => f (z,x) - mass f/G.space.card)
      rfl (fun z hz => ite_eq_left (G.flip.mp (mem_erase.mp hz).2))]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hy,G.card,
      Nat.cast_sub (by have := G.large; omega),Nat.cast_one,← q,sub_div,
      mul_div_cancel_left₀ _ G.qp.ne']
  simp [move,center,G.mem_space,hy]

end
end Entropic.Regular
