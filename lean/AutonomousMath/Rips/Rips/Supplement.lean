import Rips.Approximation
import Mathlib.Topology.Order.IntermediateValue

namespace Rips
open Finset Classical
variable {X : Type} [Fintype X] [MetricSpace X]
  {K H : ℝ → Finset (Finset X)} {S : Finset (Finset X)} {c : ℝ}

theorem Approximation.vertices (h : Approximation X K H S c) (t : ℝ) (ht : 0 ≤ t)
    (x : X) : {x} ∈ K t ∧ {x} ∈ H t := by
  obtain ⟨lo,hi⟩ := h.rips 0 le_rfl
  rw [mul_zero] at lo hi
  have hx : {x} ∈ H 0 := lo (by simp [vr])
  refine ⟨h.inc ht ?_,h.grow ht hx⟩
  have binary (w : Space (H 0)) : w.val x = 0 ∨ w.val x = 1 := by
    obtain ⟨s,hs,hz⟩ := w.property.2.2
    by_cases e : x ∈ s
    · right
      have sum := w.property.2.1
      rw [sum_eq_single x] at sum
      · exact sum
      · intro y _ ne
        exact hz y fun hy => ne (dist_eq_zero.mp
          (le_antisymm ((mem_filter.mp (hi hs)).2.2 y hy x e) dist_nonneg))
      · simp
    exact Or.inl (hz x e)
  let w : Space (H 0) := ⟨fun y => if y = x then 1 else 0,by
    refine ⟨?_,by simp,{x},hx,?_⟩
    · intro y; dsimp only; split <;> norm_num
    · intro y hy
      exact ite_eq_right (mt mem_singleton.mpr hy)⟩
  obtain ⟨e,emb⟩ := h.inclusion 0
  obtain ⟨p⟩ := e.right_inv
  let a := fun u : unitInterval => (p (u,w)).val x
  have ca : Continuous a :=
    (continuous_apply x).comp (continuous_subtype_val.comp
      (p.continuous.comp (continuous_id.prodMk continuous_const)))
  have endpt : a 1 = 1 := by
    unfold a
    rw [show p (1,w) = w from p.map_one_left w]
    simp [w]
  have startpt : a 0 = (e.invFun w).val x := by
    unfold a
    rw [show p (0,w) = e.toFun (e.invFun w) from p.map_zero_left w]
    exact congrFun (emb (e.invFun w)) x
  obtain ⟨s,hs,hz⟩ := (e.invFun w).property.2.2
  apply (h.small 0).down s hs _ (singleton_nonempty x)
  apply singleton_subset_iff.mpr
  by_contra hn
  rw [hz x hn] at startpt
  obtain ⟨u,hu⟩ := intermediate_value_univ 0 1 ca
    (show (1:ℝ)/2 ∈ Set.Icc (a 0) (a 1) by rw [startpt,endpt]; norm_num)
  change (p (u,w)).val x = _ at hu
  rcases binary (p (u,w)) with z|z <;> linarith

theorem all_vertices (X : Type) [Fintype X] [MetricSpace X] [Nonempty X] :
    ∃ K H S, Approximation X K H S (factor (Fintype.card X)) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, {x} ∈ K t ∧ {x} ∈ H t := by
  obtain ⟨K,H,S,h⟩ := approximation X
  exact ⟨K,H,S,h,h.vertices⟩

end Rips
