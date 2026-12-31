import Light.TwinOpen
import Light.TwinRigid
import Light.NetDimension
namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

open Metric UniformSpace
/-- The straight subdivision factor at index k is 2*(M k+1).
The dimension estimate allows any prescribed extra logarithmic gaps. -/
theorem schedule (b : ℕ → ℝ) :
    ∃ M : ℕ → ℕ, Rapid M ∧ ∀ k, b k ≤ Real.log (2*((M k:ℝ)+1)) := by
  choose N hN using fun k => exists_nat_gt (Real.exp (b k))
  refine ⟨fun k => max (2^((k+4)^4)) (N k),fun k => ?_,fun k => ?_⟩
  · exact le_trans (le_max_left _ _) (Nat.le_succ _)
  have he : (N k:ℝ) ≤ (max (2^((k+4)^4)) (N k) : ℕ) := by
    exact_mod_cast (le_max_right (2^((k+4)^4)) (N k))
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  linarith [hN k,Nat.cast_nonneg (α:=ℝ) (N k)]

theorem pair (M : ℕ → ℕ) : Nontrivial (Limit M) := by
  let e := (base (plan M)).lift
  refine ⟨⟨(pt (plan M) src : Limit M),(pt (plan M) dst : Limit M),dist_pos.mp ?_⟩⟩
  rw [Completion.dist_eq,e.exact_length]
  exact dp _ _

theorem open_dimension {M : ℕ → ℕ} (hm : Rapid M) {U : Set (Limit M)}
    (ho : IsOpen U) (hne : U.Nonempty) : dimH U = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ U)).trans_eq (rapid_dimension hm)) ?_
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ho x hx
  let _ := pair M
  obtain ⟨y,hy⟩ := exists_ne x
  let t := min (r/2) (dist x y)
  have ht : 0 < t := lt_min (by positivity) (dist_pos.mpr (Ne.symm hy))
  have sub : Icc 0 t ⊆ dist x '' U := by
    intro a ha
    obtain ⟨z,hz,_⟩ := (geodesic (plan M)).interpolates x y a ha.1
      (ha.2.trans (min_le_right _ _))
    have har : a < r := ha.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    exact ⟨z,h (by rw [mem_ball,dist_comm,hz];exact har),hz⟩
  have he : dimH (Icc 0 t) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc];exact nonempty_Ioo.mpr ht)]
    simp
  rw [← he]
  exact (dimH_mono sub).trans ((LipschitzWith.dist_right x).dimH_image_le U)

end
end Light.Twin
