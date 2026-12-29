import PlaneFit.Peak

/-! How much a change of orientation costs at a subdivision. -/
namespace PlaneFit
open Real
variable {V : Type*} {r τ : V → V → ℝ} {h : V → ℝ} {x y u v : V} {a l : Edges V}

namespace Peak
noncomputable def fine (P : Peak h x l) (r : V → V → ℝ) : ℝ :=
  if P.height ≤ 100*√(total r l) then 0 else 3200*total r l/P.height

variable (M : Control r h τ)
include M

theorem fine_nn (P : Peak h x l) : 0 ≤ P.fine r := by
  have nn := total_nn (fun i j => (M.pos i j).le) l
  unfold fine height
  split <;> positivity

theorem penalty (P : Peak h x l) (p : Goes x y l)
    (big : 100*√(total r l) < P.height)
    {i j : V} (hi : i ∈ verts x l) (hj : j ∈ verts x l)
    (stronger : 10000*r i j < (h j-h i)^2)
    (hd : τ P.i P.j ≠ τ i j) : P.height * |h j-h i| ≤ 1600*total r l := by
  have dist := fun {v w : V} (s : v ∈ verts x l) (t : w ∈ verts x l) =>
    M.dist_le p (P.big_ne big) s t
  exact M.change _ _ _ _ _ (dist P.left P.right) (dist hi hj)
    (dist P.left hi) (dist P.left hj) (dist P.right hi) (dist P.right hj)
    (P.strong M p big) stronger hd

theorem sign_agree (P : Peak h x l) (Q : Peak h u a) (p : Goes x y l) (q : Goes u v a)
    (sub : ∀ i ∈ verts u a, i ∈ verts x l)
    (big : 100*√(total r l) < P.height) (large : 100*√(total r a) < Q.height)
    (size : total r l ≤ 4*total r a) : τ P.i P.j = τ Q.i Q.j := by
  by_contra hd
  have b : P.height * Q.height ≤ 1600*total r l :=
    P.penalty M p big (sub _ Q.left) (sub _ Q.right) (Q.strong M q large) hd
  have s := sqrt_le_sqrt size
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]] at s
  have hi : 0 < P.height := lt_of_le_of_lt (by positivity) big
  have lo : 100*√(total r l)*(50*√(total r l)) < P.height * Q.height := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right big.le (by positivity))
      (mul_lt_mul_of_pos_left (by linarith only [s,large]) hi)
  linarith only [b,lo,sq_sqrt (total_nn (fun i j => (M.pos i j).le) l),
    total_nn (fun i j => (M.pos i j).le) l]

/-- Children of comparable size agree when both ranges are large.
For shorter children the parent pays a single additional term. -/
theorem switch (P : Peak h x l) (Q : Peak h u a) (p : Goes x y l) (q : Goes u v a)
    (sub : ∀ i ∈ verts u a, i ∈ verts x l)
    {f : ℝ} (hf : 0 ≤ f) (pay : total r l ≤ 4*total r a ∨ P.fine r ≤ f) :
    |(Q.sign r τ - P.sign r τ)*(h v-h u)| ≤ Q.extra r + P.extra r + f := by
  rw [abs_mul]
  have nonneg : 0 ≤ |h v - h u| := abs_nonneg _
  by_cases e : Q.height ≤ 100*√(total r a)
  · rw [sign, ite_eq_left e, extra, ite_eq_left e, zero_sub, abs_neg]
    have b := mul_le_mul_of_nonneg_right (P.sign_le M) nonneg
    linarith only [b,Q.bound q,e,P.extra_nn (r:=r),hf]
  by_cases d : P.height ≤ 100*√(total r l)
  · have hh : P.sign r τ = 0 := ite_eq_left d
    have he : P.extra r = 100*√(total r l) := ite_eq_left d
    rw [hh,he,sub_zero]
    have b := mul_le_mul_of_nonneg_right (Q.sign_le M) nonneg
    have bd : |h v - h u| ≤ P.height := P.cover u (sub _ List.mem_cons_self) v (sub _ q.end_mem)
    linarith only [b,bd,d,Q.extra_nn (r:=r),hf]
  rw [sign,ite_eq_right e,sign,ite_eq_right d,extra,ite_eq_right e,extra,ite_eq_right d,zero_add,zero_add]
  by_cases hd : τ P.i P.j = τ Q.i Q.j
  · simpa [hd] using hf
  rcases pay with b | b
  · exact (hd (P.sign_agree M Q p q sub (lt_of_not_ge d) (lt_of_not_ge e) b)).elim
  apply le_trans _ b
  rw [fine,ite_eq_right d]
  have hp := lt_of_not_ge d
  have hn : 0 < P.height := lt_of_le_of_lt (by positivity) hp
  have bn : P.height * Q.height ≤ 1600*total r l :=
    P.penalty M p hp (sub _ Q.left) (sub _ Q.right) (Q.strong M q (lt_of_not_ge e)) hd
  have htwo : |τ Q.i Q.j - τ P.i P.j| ≤ 2 := by
    linarith only [abs_sub (τ Q.i Q.j) (τ P.i P.j),M.unit Q.i Q.j,M.unit P.i P.j]
  apply le_trans (mul_le_mul htwo (Q.bound q) nonneg (by norm_num))
  apply (le_div_iff₀ hn).mpr
  linarith only [bn]

end Peak
end PlaneFit
