import Bic.Equilateral
import Bic.Fifth

/-! # A bound using only equilateral sets close to the paths -/
noncomputable section
open Set
namespace Bic.Rank
variable {X : Type*} [MetricSpace X] {a b : ℝ → X} {o : X}
  {L R s e ε : ℝ} {n : ℕ}

theorem PathBlock.binary (h : PathBlock a b L s n) (hc : Hyperconvex X)
    (hs : 0 ≤ s) (hR : 0 ≤ R)
    (ha : ∀ u ∈ Icc 0 L, dist o (a u) ≤ R) (hb : ∀ u ∈ Icc 0 L, dist o (b u) ≤ R) :
    Binary o R s (n+1) := by
  obtain ⟨x,y,hx,hy,B,hl,hr⟩ := h
  apply B.vertices hc hs hR
  rintro ⟨i,_|_⟩
  · simpa [Block.point,hr] using hb (y i) (hy i)
  · simpa [Block.point,hl] using ha (x i) (hx i)

theorem fifth_of_packing (h : Hyperconvex X)
    (hL : 0 < L) (ha : RoughTest a L e) (hb : RoughTest b L e)
    (he : 0 < ε) (he' : e ≤ ε) (hn : 1 ≤ n)
    (hR : 0 ≤ R) (hp : ¬ Binary o R (16*ε) (n+1))
    (h₁ : ∀ u ∈ Icc 0 L, dist o (a u) ≤ R) (h₂ : ∀ u ∈ Icc 0 L, dist o (b u) ≤ R)
    {u : ℝ} (hu : u ∈ Icc 0 L) (hd : 8*e < excess a b L u) :
    (excess a b L u)^5 ≤ 2^76*(n:ℝ)^2*ε*L^4 := by
  exact (fifth_or_block hL ha hb he he' hn hu le_rfl hd).resolve_right
    (fun H => hp (H.binary h (by positivity) hR h₁ h₂))

end Bic.Rank
