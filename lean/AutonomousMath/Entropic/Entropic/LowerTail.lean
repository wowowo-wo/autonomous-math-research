import Entropic.Tails
import Entropic.EdgeCount

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

theorem walk_legal {f : X × X → ℝ} (h : G.Legal f) (t : ℕ) : G.Legal (G.walk f t) := by
  cases t with
  | zero => exact h
  | succ => exact G.move_legal _

theorem walk_total {f : X × X → ℝ} (h : G.Legal f) (t : ℕ) :
    ∑ p ∈ G.space, G.walk f t p = mass f := by
  refine (sum_subset (subset_univ _) (fun p _ hp =>
    G.walk_legal h t p.1 p.2 (mt (G.mem_space p).mpr hp))).trans ?_
  change mass (G.walk f t) = _
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,G.move_mass (G.walk_legal h t),ih]

theorem walk_pos {f : X × X → ℝ} (h : ∀ p, 0 ≤ f p) (t : ℕ) (p) :
    0 ≤ G.walk f t p := by
  induction t generalizing p with
  | zero => exact h _
  | succ t ih =>
    rw [walk,move]
    split
    · exact div_nonneg (sum_nonneg fun z _ => ih _) G.qp.le
    · exact le_rfl

theorem walk_le_scaled {f g : X × X → ℝ} {a : ℝ} (h : ∀ p, f p ≤ a*g p)
    (t : ℕ) (p) : G.walk f t p ≤ a * G.walk g t p := by
  induction t generalizing p with
  | zero => exact h _
  | succ t ih =>
    rw [walk,walk,move,move]
    split
    · rw [← mul_div_assoc,mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => ih _) G.qp.le
    · simp

theorem space_total {f : X × X → ℝ} (h : G.Legal f) :
    ∑ p ∈ G.space, f p = mass f := G.walk_total h 0

theorem space_pos {f : X × X → ℝ} (h : G.Legal f) (hf : Law f) :
    0 < (G.space.card:ℝ) := by
  apply Nat.cast_pos.mpr
  apply card_pos.mpr
  by_contra e
  have hh := (G.space_total h).trans hf.total
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at hh
  exact zero_ne_one hh

theorem lower_tail (f : X × X → ℝ) (legal : G.Legal f) (hf : Law f)
    (t : ℕ) (u : ℝ) (hu : 0 < u) :
    G.tail f u - G.q^t / (G.space.card * u) ≤ G.tv (G.walk f t) := by
  let E := G.space.filter fun p => u < f p
  let g := fun p => if u < f p then f p else 0
  let N : ℝ := G.space.card
  have hn : 0 < N := G.space_pos legal hf
  have lg : G.Legal g := by
    intro x y h
    simp [g,legal x y h]
  have mg : mass g = G.tail f u := (G.space_total lg).symm
  have gf (p) : g p ≤ f p := by unfold g; split; exact le_rfl; exact hf.pos _
  have valid (p) (hp : p ∈ E) := (G.mem_space p).mp (mem_filter.mp hp).1
  have size : (E.card:ℝ) ≤ 1/u := by
    apply (le_div_iff₀ hu).mpr
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun p hp => (mem_filter.mp hp).2.le).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ E) fun p _ _ => hf.pos p).trans_eq hf.total)
  have bound (p) : g p ≤ E.card * G.directed E 0 p := by
    simp only [directed]
    by_cases e : p ∈ E
    · rw [ite_eq_left e,mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr ⟨p,e⟩) : (0:ℝ) < E.card).ne']
      exact (gf p).trans ((single_le_sum (fun i _ => hf.pos i) (mem_univ p)).trans_eq hf.total)
    rw [ite_eq_right e,mul_zero]
    unfold g
    split
    · rename_i h
      by_cases hp : p ∈ G.space
      · exact False.elim (e (mem_filter.mpr ⟨hp,h⟩))
      exact le_of_eq (legal _ _ (mt (G.mem_space p).mpr hp))
    · exact le_rfl
  let B := G.reached E t
  have pt (p) : 2*G.walk g t p - G.walk f t p + 1/N -
      (if p ∈ B then 2/N else 0) ≤ |G.walk f t p - 1/N| := by
    split
    · have w := G.walk_le_scaled (a := 1) (f := g) (g := f) (fun x => by simpa using gf x) t p
      linarith [le_abs_self (G.walk f t p - 1/N),show 2/N = 2*(1/N) by ring]
    rename_i e
    have w := G.walk_le_scaled bound t p
    rw [walk_directed,show G.directed E t p = 0 from
      Classical.byContradiction fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩),mul_zero] at w
    linarith [neg_le_abs (G.walk f t p - 1/N)]
  have hh := sum_le_sum (s := G.space) fun p _ => pt p
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,G.walk_total lg,mg,
    G.walk_total legal,hf.total,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne',
    ← sum_filter,sum_const,nsmul_eq_mul] at hh
  have count : ((G.space.filter fun p => p ∈ B).card:ℝ)*(2/N) ≤ 2*(G.q^t/(N*u)) := by
    have sub : (G.space.filter fun p => p ∈ B) ⊆ B := fun _ h => (mem_filter.mp h).2
    have c := ((Nat.cast_le (α := ℝ)).mpr (card_le_card sub)).trans (G.reach_size E valid t)
    refine (mul_le_mul_of_nonneg_right (c.trans (mul_le_mul_of_nonneg_right size
      (pow_nonneg G.qp.le t))) (show 0 ≤ 2/N by positivity)).trans_eq ?_
    ring
  unfold tv
  unfold N at hh count
  linarith only [hh,count]

end
end Entropic.Regular
