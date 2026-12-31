import Entropic.TopScore

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

def walk (f : X × X → ℝ) : ℕ → X × X → ℝ
  | 0 => f
  | t+1 => G.move (walk f t)

theorem walk_directed (E : Finset (X × X)) (t : ℕ) :
    G.walk (G.directed E 0) t = G.directed E t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,ih,directed]

theorem walk_sum (f : X × X → ℝ) (t : ℕ) (z : X × X) :
    G.walk f t z = ∑ y, f y * G.directed {y} t z := by
  induction t generalizing z with
  | zero => simp [walk,directed,mul_ite]
  | succ t ih =>
    change G.move (G.walk f t) z = ∑ y, f y * G.move (G.directed {y} t) z
    by_cases hz : z.2 ∈ G.N z.1
    · simp only [move,ite_eq_left hz,ih,div_eq_mul_inv,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    · simp [move,hz]

private theorem score_eq (f σ : X × X → ℝ) (t : ℕ) :
    ip f (fun y => ∑ z ∈ G.space, σ z * G.directed {y} t z) =
      ∑ z ∈ G.space, σ z * G.walk f t z := by
  simp only [ip,walk_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem capped_tv (k t : ℕ) (ε : ℝ) (hk : 1 ≤ k) (hs : k ≤ G.space.card)
    (uniform : ∀ E : Finset (X × X), (∀ p ∈ E, p.2 ∈ G.N p.1) →
      E.card = k → G.tv (G.directed E t) ≤ ε)
    (f : X × X → ℝ) (legal : G.Legal f) (hf : Law f)
    (cap : ∀ x, f x ≤ 1/(k:ℝ)) : G.tv (G.walk f t) ≤ ε := by
  let u := 1/(G.space.card:ℝ)
  let σ := fun z => if u ≤ G.walk f t z then (1:ℝ) else -1
  obtain ⟨E,valid,hc,h⟩ := G.top_score k hk hs f legal hf cap
    (fun y => ∑ z ∈ G.space, σ z * G.directed {y} t z)
  rw [score_eq,score_eq,walk_directed] at h
  have eq : (∑ z ∈ G.space, |G.walk f t z - u|) =
      (∑ z ∈ G.space, σ z * G.walk f t z) - ∑ z ∈ G.space, σ z*u := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    by_cases e : u ≤ G.walk f t z
    · simp [σ,e,abs_of_nonneg (sub_nonneg.mpr e)]
    · simp [σ,e,abs_of_neg (sub_neg.mpr (lt_of_not_ge e)),neg_sub]
      ring
  have hr : (∑ z ∈ G.space, σ z * G.directed E t z) - (∑ z ∈ G.space, σ z*u) ≤
      ∑ z ∈ G.space, |G.directed E t z - u| := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro z _
    rw [← mul_sub]
    unfold σ
    split
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have he := uniform E valid hc
  unfold tv at he ⊢
  dsimp [u] at eq hr
  linarith only [eq,hr,h,he]

end
end Entropic.Regular
