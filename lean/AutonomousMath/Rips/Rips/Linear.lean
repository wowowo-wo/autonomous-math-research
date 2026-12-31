import Rips.Charges
import Rips.Events
import Rips.Size

namespace Rips
open Finset Classical
noncomputable section

variable {X : Type} [Fintype X] [MetricSpace X] [Nonempty X]

structure Good {m : ℕ} (Q : ℕ) (π : Fin m → X → X) (r : Fin m → ℝ) : Prop where
  late : ∀ i j, i ≤ j → ∀ x, π j (π i x) = π j x
  early : ∀ i j, i ≤ j → ∀ x, π i (π j x) = π j x
  diam : ∀ i x y, π i x = π i y → dist x y ≤ 8192*(Q:ℝ)*r i
  size : (full π r).card ≤ 104*Fintype.card X

theorem linear [LinearOrder X] {m Q : ℕ} {r : Fin m → ℝ}
    (pos : ∀ i, 0 < r i) (grow : ∀ i j, i < j → 2*r i ≤ r j)
    (first : ∀ x y : X, x ≠ y → ∃ j, dist y x ≤ r j ∧
      (∀ i, dist y x ≤ r i → j ≤ i) ∧ r j ≤ 2*dist y x)
    (hq : 1 ≤ Q) (hn : 4*Fintype.card X ≤ 2^Q) :
    ∃ π : Fin m → X → X, Good Q π r := by
  obtain ⟨D,hd,cov⟩ := nets r pos grow first
  obtain ⟨f,hf,nested,fee⟩ := charges pos grow (by omega : 1 ≤ m^2+1)
    (by omega) hq hn D
  refine ⟨rep f,rep_later f nested,rep_earlier f nested,?_,?_⟩
  · intro i x y h
    have hxy := (rep_eq_iff f i x y).mp h
    have t := dist_triangle x (f i x) y
    rw [dist_comm (f i x) y,hxy] at t
    have h' := hf i x
    rw [hxy] at h'
    linarith only [t,h',hf i y]
  have hh : (∑ i, ∑ s ∈ nonsing (rep f i) (r i), (4:ℝ)^s.card) ≤ 5*D.card := by
    apply le_trans _ fee
    refine sum_le_sum fun i _ => (nonsing_le pos cov (rep f i) i).trans_eq ?_
    refine sum_congr rfl fun p _ => ?_
    convert congrArg (fun n : ℕ => (8:ℝ)^n - 8) (rep_card f i (ball (2*r p.2) p.1)) using 1 <;> congr 5 <;> exact Subsingleton.elim _ _
  have bound : ((full (rep f) r).card:ℝ) ≤ 104*Fintype.card X := by
    have h' : (D.card:ℝ) ≤ 10*Fintype.card X := by exact_mod_cast hd
    linarith only [hh,h',full_bound f nested r]
  exact_mod_cast bound

end
end Rips
