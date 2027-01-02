import Bic.Curvature
open Set
noncomputable section
namespace Bic.Sector

theorem active_all {a b r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha' : 100*(a*r) ≤ 1) (hb' : 100*(b*s) ≤ 1)
    (hv : |r-s| < cost (r-s) (a*r^2-b*s^2)) (p k : ℝ) :
    ∃ m δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      cost (r-s) (a*r^2-b*s^2) + m*u ≤
        cost ((r+u*p)-(s+u*k)) (a*(r+u*p)^2-b*(s+u*k)^2) := by
  by_cases hne : p ≠ 0 ∨ k ≠ 0
  · rcases lt_trichotomy 0 (a*r^2-b*s^2) with h|h|h
    · exact active_support ha hb hr hs ha' hb' h hv p k hne
    · rw [← h,cost_dominated (by simp)] at hv
      exact (lt_irrefl _ hv).elim
    · have he (x y t u : ℝ) : cost (x-y) (t-u) = cost (y-x) (u-t) := by
        simpa only [neg_sub] using (cost_neg (x-y) (t-u)).symm
      rw [he,abs_sub_comm] at hv
      obtain ⟨m,δ,hd,hm⟩ := active_support hb ha hs hr hb' ha' (by linarith) hv k p hne.symm
      refine ⟨m,δ,hd,fun u hu => ?_⟩
      rw [he,he (r+u*p)]
      exact hm u hu
  · push Not at hne
    exact ⟨0,1,one_pos,by simp [hne.1,hne.2]⟩

theorem coeff (x : Sector) :
    ∃ a : ℝ, 0 ≤ a ∧ 100*(a*x.r) ≤ 1 ∧ a*x.r^2 = x.x := by
  rcases eq_or_lt_of_le x.radial with h|h
  · exact ⟨0,le_rfl,by simp,by nlinarith [x.pos,x.thin]⟩
  refine ⟨x.x/x.r^2, div_nonneg x.pos (sq_nonneg _), ?_, div_mul_cancel₀ _ (by positivity)⟩
  field_simp
  linarith [x.thin]

theorem centered (a b R S : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (ha' : 100*(a*R) ≤ 1) (hb' : 100*(b*S) ≤ 1) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I)
    (hv : |x*R-y*S| < cost (x*R-y*S) (a*(x*R)^2-b*(y*S)^2)) :
    CenteredWithin (I ×ˢ I) (fun u v => cost (u*R-v*S) (a*(u*R)^2-b*(v*S)^2)) x y := by
  intro p q
  obtain ⟨m,δ,hd,hm⟩ := active_all ha hb (mul_nonneg hx.1 hR) (mul_nonneg hy.1 hS)
    (by nlinarith [mul_le_mul_of_nonneg_right hx.2 (mul_nonneg ha hR)])
    (by nlinarith [mul_le_mul_of_nonneg_right hy.2 (mul_nonneg hb hS)]) hv (p*R) (q*S)
  refine ⟨δ,hd,?_⟩
  intro h hh hl _ _
  have neg := hm (-h) (by rwa [abs_neg,abs_of_pos hh])
  have pos := hm h (by rwa [abs_of_pos hh])
  rw [show x*R + -h*(p*R) = (x-h*p)*R by ring,show y*S + -h*(q*S) = (y-h*q)*S by ring] at neg
  rw [show x*R + h*(p*R) = (x+h*p)*R by ring,show y*S + h*(q*S) = (y+h*q)*S by ring] at pos
  linarith only [neg,pos]
end Bic.Sector
