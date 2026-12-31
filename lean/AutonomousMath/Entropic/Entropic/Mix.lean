import Entropic.Iterate
import Entropic.Truncate

namespace Entropic.Regular
open Real Finset
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

theorem mix_law (γ : ℝ) (hγ : 0 < γ) (hu : γ ≤ 1)
    (gap : ∀ a : X → ℝ, mass a = 0 →
      ip (G.kernel.act a) (G.kernel.act a) ≤ (1-γ)*ip a a)
    (p : X × X → ℝ) (lp : G.Legal p) (hp : Law p)
    (b : ℕ) (M D : ℝ) (hm : 0 < M)
    (hd : log G.space.card - entropy p ≤ D) :
    G.tv (G.advance p b) ≤ (D+1)/M + (√(1-γ/8))^b*exp (M/2)/2 := by
  have hs : G.space.Nonempty := by
    by_contra h
    have eq := (G.sum_legal lp).trans hp.total
    rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty] at eq
    exact zero_ne_one eq
  have sup (f : X × X → ℝ) (l : G.Legal f) (x : X × X) (hx : x ∉ G.space) : f x = 0 :=
    l _ _ (mt (G.mem_space x).mpr hx)
  have law : Law (G.advance p b) := by
    induction b with
    | zero => exact hp
    | succ b ih => exact G.move_law (G.move_legal _) (G.move_law (G.advance_legal lp b) ih)
  refine truncate_tv G.space hs p _ hp law (sup _ lp) (sup _ (G.advance_legal lp b))
    (fun h => G.advance h b) _ M D (by positivity) hm hd ?_
  intro h hh
  have legal : G.Legal h := by
    intro x y hn
    apply le_antisymm _ (hh (x,y)).1
    exact (hh (x,y)).2.trans_eq (lp x y hn)
  have t := G.advance_sq γ hγ hu gap hs legal b
  dsimp only at t
  rw [G.center_sq,G.advance_mass legal,← G.sq_legal legal] at t
  refine ⟨fun x _ => G.advance_le (fun y => (hh y).2) b x,?_,?_⟩
  · rw [G.sum_legal (G.advance_legal legal b),G.advance_mass legal]
  rw [← pow_mul,Nat.mul_comm,pow_mul,sq_sqrt (by linarith : 0 ≤ 1-γ/8)]
  exact t

theorem mix (γ : ℝ) (hγ : 0 < γ) (hu : γ ≤ 1)
    (gap : ∀ a : X → ℝ, mass a = 0 →
      ip (G.kernel.act a) (G.kernel.act a) ≤ (1-γ)*ip a a)
    (E : Finset (X × X)) (he : E.Nonempty) (hv : ∀ p ∈ E, p.2 ∈ G.N p.1)
    (s b : ℕ) (M D : ℝ) (hm : 0 < M)
    (hd : log G.space.card - entropy (G.directed E s) ≤ D) :
    G.tv (G.directed E (s+2*b)) ≤ (D+1)/M + (√(1-γ/8))^b*exp (M/2)/2 := by
  rw [← G.advance_dir E s b]
  exact G.mix_law γ hγ hu gap _ (G.legal E hv s) (G.directed_law E he hv s) b M D hm hd
end
end Entropic.Regular
