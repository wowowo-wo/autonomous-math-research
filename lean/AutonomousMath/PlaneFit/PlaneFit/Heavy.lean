import PlaneFit.Match

/-! At a split isolating one long edge, that edge pays the three possible
changes of orientation. -/
namespace PlaneFit
open Real
variable {V : Type*} {r τ : V → V → ℝ} {h : V → ℝ}
  {x y i j : V} {l : Edges V}

private theorem cheap_edge (hp : 0 < r i j) (small : |h j - h i| ≤ 100 * √(r i j)) :
    2 * |h j - h i| ≤ 20200 * fee r h i j := by
  have a := sqrt_pos_of_pos hp
  have p := mul_le_mul small (show |h j - h i| + √(r i j) ≤ 101 * √(r i j) by linarith)
    (by positivity) (by positivity)
  unfold fee
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [p,sq_sqrt hp.le]

namespace Peak
variable (M : Control r h τ)
include M

theorem heavy_extra (P : Peak h x l) (p : Goes x y l) (e : (i,j) ∈ l)
    (long : total r l ≤ 2*r i j) :
    P.extra r ≤ 20200 * fee r h i j := by
  have hr := M.pos i j
  have hp := total_pos M.pos (List.ne_nil_of_mem e)
  have a := sqrt_pos_of_pos hp
  have hs := M.dist_le p (List.ne_nil_of_mem e) (p.edge_mem e).1 (p.edge_mem e).2
  have z := P.cover i (p.edge_mem e).1 j (p.edge_mem e).2
  change |h j-h i| ≤ P.height at z
  unfold extra
  split
  · rename_i hh
    unfold fee
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    have h' : |h j-h i| + √(r i j) ≤ 101 * √(total r l) := by
      linarith only [sqrt_le_sqrt hs,z,hh]
    linarith only [mul_le_mul_of_nonneg_left h' a.le, sq_sqrt hp.le,long]
  · exact mul_nonneg (by norm_num) (fee_nn hr)

theorem heavy_fine (P : Peak h x l) (p : Goes x y l) (e : (i,j) ∈ l)
    (long : total r l ≤ 2*r i j) :
    P.fine r ≤ 12800 * fee r h i j := by
  have hr := M.pos i j
  have hp := total_pos M.pos (List.ne_nil_of_mem e)
  unfold fine
  split
  · exact mul_nonneg (by norm_num) (fee_nn hr)
  · rename_i large
    have hs := M.dist_le p (List.ne_nil_of_mem e) (p.edge_mem e).1 (p.edge_mem e).2
    have z : |h j-h i| ≤ P.height := P.cover i (p.edge_mem e).1 j (p.edge_mem e).2
    have a : 0 < P.height := lt_of_le_of_lt (by positivity) (lt_of_not_ge large)
    have hb : |h j-h i| + √(r i j) ≤ 2*P.height := by
      linarith only [lt_of_not_ge large,z,sqrt_le_sqrt hs,sqrt_nonneg (total r l)]
    have t := mul_le_mul long hb (by positivity) (by positivity)
    unfold fee
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ a (by positivity)).mpr
    linarith only [t]

theorem central_edge (P : Peak h x l) (p : Goes x y l) (e : (i,j) ∈ l) :
    |(τ i j - P.sign r τ)*(h j-h i)| ≤ 2*P.extra r + P.fine r + 20200*fee r h i j := by
  rw [abs_mul]
  have two : |τ i j-P.sign r τ| ≤ 2 := by
    linarith only [abs_sub (τ i j) (P.sign r τ),M.unit i j,P.sign_le M]
  have nonneg : 0 ≤ 20200 * fee r h i j := mul_nonneg (by norm_num) (fee_nn (M.pos i j))
  have hf := P.fine_nn M
  have he := P.extra_nn (r:=r)
  by_cases d : τ P.i P.j = τ i j ∧ 100*√(total r l) < P.height
  · rw [sign,ite_eq_right d.2.not_ge,d.1,sub_self,abs_zero,zero_mul]
    linarith only [he,hf,nonneg]
  apply le_trans (mul_le_mul_of_nonneg_right two (abs_nonneg _))
  by_cases a : P.height ≤ 100*√(total r l)
  · have z : |h j-h i| ≤ P.height := P.cover i (p.edge_mem e).1 j (p.edge_mem e).2
    rw [extra,ite_eq_left a]
    linarith only [z,a,hf,nonneg]
  by_cases b : |h j-h i| ≤ 100*√(r i j)
  · linarith only [cheap_edge (M.pos i j) b,hf,he]
  have strength : 10000*r i j < (h j-h i)^2 := by
    have t := pow_lt_pow_left₀ (lt_of_not_ge b) (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at t
    linarith only [t,sq_sqrt (M.pos i j).le]
  have pen := P.penalty M p (lt_of_not_ge a) (p.edge_mem e).1 (p.edge_mem e).2 strength
    (fun z => d ⟨z,lt_of_not_ge a⟩)
  have u : 2*|h j-h i| ≤ P.fine r := by
    rw [fine,ite_eq_right a]
    apply (le_div_iff₀ (lt_of_le_of_lt (by positivity) (lt_of_not_ge a))).mpr
    linarith only [pen]
  linarith only [u,he,nonneg]

end Peak
end PlaneFit
