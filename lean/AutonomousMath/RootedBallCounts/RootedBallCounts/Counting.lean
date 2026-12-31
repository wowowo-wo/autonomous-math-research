import RootedBallCounts.Code
import RootedBallCounts.UpperCount

namespace RootedBallCounts
namespace Distances
open Finset Encoding Carving
noncomputable section
open scoped Classical

variable {D : Type} {W : D → Type} [∀ d, Fintype (W d)]
variable {V X : Type} [Fintype V] [Fintype X] [Fintype D] {s q k m : ℕ}
variable {H : ∀ d, Distances (W d)}

def Separated (G : Distances V) := ∀ x y, G.d x y = 0 → x = y

omit [Fintype V] in
theorem connected {G : Distances V} (geo : G.Geodesic) (sep : G.Separated)
    (x y : V) : Relation.ReflTransGen (fun a b => G.d a b = 1) x y := by
  generalize h : G.d x y = n
  induction n generalizing x with
  | zero =>
    rw [sep x y h]
  | succ n ih =>
    obtain ⟨z,d,t⟩ := geo x y 1 (by omega)
    exact .head d (ih z (by omega))

/-- A finite upper bound for every list of allowable charts. The graph is
represented by its integral geodesic metric, with edges exactly at distance
one. Neither uniqueness nor prescribed frequencies of the charts are needed. -/
theorem counting (G : X → Distances V) (base : V)
    (geo : ∀ i, (G i).Geodesic) (sep : ∀ i, (G i).Separated)
    (diff : Different G)
    (chartGeo : ∀ d, (H d).Geodesic)
    (size : ∀ d, Fintype.card (W d) ≤ Fintype.card V)
    (obs : ∀ i p, Nonempty (Observation H (G i) s p))
    (hs : 10^7 ≤ s) (hq : 2 * budget (Fintype.card V) s ≤ q)
    (Δ : ℕ) (degree : ∀ i x, ((G i).unit x).card ≤ Δ+1)
    (r e : ℝ) (hr : 0 < r) (hr' : r < 1) (he0 : 0 ≤ e) (he : (1-r^s)*e = r^s)
    (limit : min ((1-r^2) * Fintype.card V * (1 + q*e) / r^2 +
        2 * (Fintype.card V * (overlapCap : ℝ)) / ((s+1 : ℕ) : ℝ))
        ((Fintype.card V : ℝ) * Δ) ≤ (k : ℝ))
    (exception : 2 * (Fintype.card V * (overlapCap : ℝ)) / ((s+1 : ℕ) : ℝ) ≤ (m : ℝ)) :
    Fintype.card X ≤ Fintype.card D +
      (Fintype.card D ^ q * (300*s+1)^q) *
        (((q*(q^7))*(q*(q^7))+1)^k *
         ((q*Fintype.card V)*(q*Fintype.card V)+1)^m) := by
  obtain ⟨A⟩ := atlas H chartGeo size hs (show budget (Fintype.card V) s ≤ q by omega)
  let P (i : X) := Classical.choice (plan (geo i) hs)
  let O (i : X) (p : V) := Classical.choice (obs i p)
  let early i := (P i).early (A.many (types (P i) base q (O i)))
  let late i := (P i).late
  have bound (i : X) :
      min ((1-r^2) * Fintype.card V * (1 + (early i).length*e) / r^2 +
        2 * (Fintype.card V * (overlapCap : ℝ)) / ((s+1 : ℕ) : ℝ))
        ((Fintype.card V : ℝ) * Δ) ≤ (k : ℝ) := by
    have len : (early i).length ≤ q := by
      have h := (P i).lenA
      simp only [early,Plan.early,List.length_map,List.length_attach]
      omega
    have nonneg : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hr.le hr'.le)
    refine le_trans (min_le_min ?_ le_rfl) limit
    exact add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) he0) _)
        (mul_nonneg nonneg (Nat.cast_nonneg _))) (sq_nonneg _)) _
  have ball (i : X) (x y : V) : y ∈ (G i).unit x ↔ x = y ∨ edges G i x y := by
    rw [mem_unit]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos ((G i).d x y) with z | z
      · exact .inl (sep i x y z)
      · exact .inr (by unfold edges; omega)
    · rintro (rfl | h)
      · rw [(G i).self]; omega
      · exact le_of_eq h
  have estimate := partition_count (readers H A.pos (Fintype.card V))
    (full H (edges G)) (edges G)
    (fun i x y h => ((G i).symm y x).trans h)
    (fun i => connected (geo i) (sep i)) diff
    (fun i => (G i).unit) ball early late (by omega) (by omega)
    (fun i => (P i).osc_early _) (fun i => (P i).osc_late)
    overlapCap (fun i => (P i).cap) r e hr hr' he0 he Δ degree bound exception
    (fun i => code G diff i base size A (P i) (O i) (by omega) hq)
  simpa only [Header,Letter,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using estimate

end
end Distances
end RootedBallCounts
