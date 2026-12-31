import RootedBallCounts.Graphs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RootedBallCounts
namespace Graphs
open SimpleGraph Encoding Real
open scoped Classical

variable {V X : Type} [Fintype X] [Fintype V]

theorem adjacency_count (E : X → SimpleGraph V)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (Δ : ℕ) (deg : ∀ i x, (E i).degree x ≤ Δ) :
    Fintype.card X ≤ ((Fintype.card V + 1)^Δ) ^ Fintype.card V := by
  have enc (i : X) (x : V) : ∃ u : Fin Δ → Option V,
      ∀ y, reports some u y ↔ (E i).Adj x y := by
    obtain ⟨u,hu⟩ := pack (k := Δ) some ((E i).neighborFinset x)
      (by rw [card_neighborFinset_eq_degree]; exact deg i x) (fun p _ => ⟨p,rfl⟩)
    exact ⟨u,fun y => (hu y).trans (mem_neighborFinset _ _ _)⟩
  choose f hf using enc
  have inj : Function.Injective f := by
    intro i j eq
    apply distinct
    refine ⟨⟨Equiv.refl _,fun {x y} => ?_⟩⟩
    change (E j).Adj x y ↔ (E i).Adj x y
    rw [← hf, ← hf, eq]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] using
    Fintype.card_le_of_injective f inj

theorem short_log {n R : ℝ} (nr : R ≤ n) (lo : 1 ≤ R) (hi : R ≤ 10^11) :
    log (n+1) ≤ 100 * log (2*n/R) := by
  have rp : 0 < R := by linarith
  have np : 0 < n := by linarith
  have h : 2 ≤ 2*n/R := (le_div_iff₀ rp).mpr (by linarith)
  have hp : 0 < 2*n/R := by linarith
  have bound : R ≤ (2*n/R)^99 :=
    le_trans hi (le_trans (by norm_num : (10:ℝ)^11 ≤ 2^99) (pow_le_pow_left₀ (by norm_num) h _))
  have large : n+1 ≤ (2*n/R)^100 := by
    rw [pow_succ]
    exact le_trans (by field_simp; linarith : n+1 ≤ R * (2*n/R))
      (mul_le_mul_of_nonneg_right bound hp.le)
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) large

theorem log_adjacency {F n Δ : ℕ} (b : F ≤ ((n+1)^Δ)^n) :
    log (max 1 (F:ℝ)) ≤ n * (Δ * log ((n:ℝ)+1)) := by
  have b' : (F:ℝ) ≤ (((n:ℝ)+1)^Δ)^n := by exact_mod_cast b
  have a := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) F))
    (max_le (one_le_pow₀ (one_le_pow₀ (by linarith))) b')
  simpa only [log_pow] using a

theorem small_scale {n R C Δ : ℝ} (nr : R ≤ n) (lo : 1 ≤ R) (hi : R ≤ 10^11)
    (hc : 10^13 ≤ C) (hd : 0 ≤ Δ) (dn : Δ ≤ n) :
    n * (Δ * log (n+1)) ≤
      C * (n / R * log n + n * log (2*(n/R)) * min Δ (exp (C * log (2*(n/R)) / R) - 1)) := by
  have h : 1 ≤ n := by linarith
  have rp : 0 < R := by linarith
  have np : 0 < n := by linarith
  have cp : 0 ≤ C := by linarith
  have ratio : 1 ≤ n/R := (one_le_div rp).mpr nr
  have l : 0 ≤ log (2*(n/R)) := log_nonneg (by linarith)
  have b := short_log nr lo hi
  rw [mul_div_assoc] at b
  have le : log (n+1) ≤ C * log (2*(n/R)) / R := by
    apply b.trans
    rw [le_div_iff₀ rp,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) l
  have e := Real.exp_le_exp.mpr le
  rw [exp_log (by positivity)] at e
  rw [min_eq_left (by linarith : Δ ≤ exp (C * log (2*(n/R)) / R) - 1)]
  have t := b.trans (mul_le_mul_of_nonneg_right (show 100 ≤ C by linarith) l)
  have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t hd) np.le
  have pos := mul_nonneg cp (mul_nonneg (div_nonneg np.le rp.le) (log_nonneg h))
  linarith only [z,pos]

end Graphs
end RootedBallCounts
