import PlanarHull.Packing

/-! # Equilateral sets of maximal diameter inside balls with grid centers -/


namespace PlanarHull
noncomputable section


variable {n : ℕ} {w : ℤ → ℕ}

namespace Packing

def wide (i : Fin n) : Fin (2*n) := ⟨i.val,by omega⟩
def centered (i : Fin n) (t : Index (2*n*(2*n))) := step (wide i) t - n

theorem at_end (i : Fin n) : centered i (tip (2*n*(2*n))) = (n:ℝ) := by
  rw [centered,finish,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem signed_valid (hn : 0 < n) (i : Fin n) : SignedRamp (centered i) := by
  have k := valid (n := 2*n) (by omega) (wide i)
  constructor
  · intro t
    rw [at_end,centered]
    linarith [k.nn t]
  · intro t
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (k.top t)
  · intro s t le
    exact sub_le_sub (k.mono le) le_rfl
  intro s t le
  rw [centered,centered,sub_sub_sub_cancel_right]
  exact k.rise s t le

theorem signed_detect {i j : Fin n} (h : i < j) :
    ∃ t, |centered i t - centered j t| = 2*(n:ℝ) := by
  obtain ⟨t,ht⟩ := detect (show wide i < wide j from h)
  exact ⟨t,by rw [centered,centered,sub_sub_sub_cancel_right,ht,Nat.cast_mul,Nat.cast_ofNat]⟩

end Packing

open Packing in
theorem Band.signed (B : Band w (2*n*(2*n))) (hn : 0 < n) :
    ∃ F : Fin n → Pt → ℝ,
      Isometric w (fun i j : Fin n => if i = j then 0 else 2*(n:ℝ)) F ∧
      ∀ i, F i (B.x (2*n*(2*n))) = n := by
  have met : Metric (fun i j : Fin n => if i = j then 0 else 2*(n:ℝ)) := by
    refine ⟨by simp,fun i j => by simp [eq_comm],?_⟩
    intro i j k
    by_cases h : i = j
    · simp [h]
    rw [ite_eq_right h]
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨F,iso,_,_,base⟩ := B.realize_signed met centered (signed_valid hn)
    (by
      intro i j t
      split
      · next eq => simp [eq]
      rw [centered,centered,sub_sub_sub_cancel_right]
      have bounds (a : Fin n) : 0 ≤ step (wide a) t ∧ step (wide a) t ≤ 2*(n:ℝ) := by
        rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul]
        exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (min_le_left _ _)⟩
      exact abs_le.mpr (by constructor <;> linarith [(bounds i).1,(bounds i).2,
        (bounds j).1,(bounds j).2]))
    (by
      intro i j
      split
      · next eq => exact ⟨tip _,by simp [eq]⟩
      next ne =>
        rcases lt_or_gt_of_ne ne with lt|gt
        · exact signed_detect lt
        obtain ⟨t,h⟩ := signed_detect gt
        exact ⟨t, (abs_sub_comm ..).trans h⟩)
  exact ⟨F,iso,fun i => (base i).trans (at_end i)⟩

end
end PlanarHull
