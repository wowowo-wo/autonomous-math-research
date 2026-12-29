import Hierarchy.Scale
import Hierarchy.Join

namespace Hierarchy
variable {V ι : Type*} [Fintype ι] {G : SimpleGraph V} {c : V → ℝ}
  {w : ι → ℝ} {r : ι → V → ℕ} {U N : Finset V}

noncomputable def meanCost (G : SimpleGraph V) (c : V → ℝ) (w : ι → ℝ)
    (r : ι → V → ℕ) (N : Finset V) (x : V) : ℝ :=
  ∑ i, w i * price c (hubs G N (r i) x)

theorem meanCost_le (hc : ∀ x, 0 < c x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i,w i = 1)
    (r : ι → V → ℕ) (G : SimpleGraph V) (N : Finset V) (x : V) :
    meanCost G c w r N x ≤ price c N := by
  calc
    _ ≤ ∑ i,w i * price c N := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (price_mono_pos hc (hubs_sub G N (r i) x)) (hw i)
    _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]

theorem GoodOrder.relax {b d : V → ℝ} (h : GoodOrder G N c b)
    (le : ∀ x ∈ N, b x ≤ d x) : GoodOrder G N c d := by
  obtain ⟨s,inj,cost⟩ := h
  exact ⟨s,inj,fun x hx => (cost x hx).trans (le x hx)⟩

variable [DecidableEq V]

theorem loss_empty (c : V → ℝ) (w : ι → ℝ) (r : ι → V → ℕ) (G : SimpleGraph V)
    (N : Finset V) (x : V) :
    loss c w (fun i => hubs G N (r i)) x ∅ = meanCost G c w r N x := by
  simp only [loss, Finset.sdiff_empty, meanCost]

theorem loss_whole (c : V → ℝ) (w : ι → ℝ) (r : ι → V → ℕ) (G : SimpleGraph V)
    (N : Finset V) (x : V) :
    loss c w (fun i => hubs G N (r i)) x N = 0 := by
  have e (i : ι) : hubs G N (r i) x \ N = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (hubs_sub G N _ _)
  simp [loss, e, price]

theorem drop (hc : ∀ x, 0 < c x) (hw : ∀ i, 0 ≤ w i)
    (r : ι → V → ℕ) (G : SimpleGraph V) (sub : U ⊆ N) (x : V) :
    meanCost G c w r U x + loss c w (fun i => hubs G N (r i)) x U ≤
      meanCost G c w r N x := by
  unfold loss meanCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have ds : Disjoint (hubs G U (r i) x) (hubs G N (r i) x \ U) :=
    Finset.disjoint_left.mpr fun y a b => (Finset.mem_sdiff.mp b).2 (hubs_sub _ _ _ _ a)
  have sub' : hubs G U (r i) x ∪ (hubs G N (r i) x \ U) ⊆ hubs G N (r i) x :=
    Finset.union_subset (hubs_restrict G (r i) x sub) Finset.sdiff_subset
  have b := price_mono_pos hc sub'
  unfold price at b ⊢
  rw [Finset.sum_union ds] at b
  exact b

end Hierarchy
