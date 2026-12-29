import HubLabels.Separator

namespace HubLabels
open Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {c w : V → ℝ} {r : Rank V} {N A B S U : Finset V}

theorem Split.inside (h : Split G r N A B S) : S ⊆ N ∧ A ∪ B ⊆ N \ S := by
  rw [h.cover]
  exact ⟨subset_union_left,fun x a => mem_sdiff.mpr
    ⟨mem_union_right _ a,disjoint_right.mp h.ds a⟩⟩

theorem Split.local_hubs (h : Split G r N A B S)
    (cl : ClosedIn G (N \ S) U) (x : V) (hx : x ∈ U) :
    hubs G N r.val x ⊆ S ∪ hubs G U r.val x := by
  intro v hv
  obtain ⟨vn,p⟩ := hubs_mem.mp hv
  by_cases vs : v ∈ S
  · exact mem_union_left _ vs
  have sub : (N.filter fun y => r.val v ≤ r.val y) ⊆ N \ S := by
    intro y hy
    obtain ⟨yn,le⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨yn,fun ys => le.not_gt (h.first y ys v (mem_sdiff.mpr ⟨vn,vs⟩))⟩
  exact mem_union_right _ (hubs_mem.mpr ⟨cl.follow hx (p.mono sub),
    follow_in_piece cl hx p sub fun _ a u => mem_filter.mpr ⟨u,(mem_filter.mp a).2⟩⟩)

theorem Split.side_cost (h : Split G r N A B S) (hc : ∀ x, 0 < c x)
    (hw : ∀ x, 0 < w x) (us : U ⊆ N \ S) (cl : ClosedIn G (N \ S) U) :
    ∑ x ∈ U,w x * price c (hubs G N r.val x) ≤
      price w U * price c S + totalCost G c w r U := by
  change _ ≤ (∑ x ∈ U, w x) * price c S + ∑ x ∈ U, _
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw x).le
  have ds : Disjoint S (hubs G U r.val x) :=
    disjoint_of_subset_right ((hubs_sub _ _ _ _).trans us) disjoint_sdiff
  exact (price_mono hc (h.local_hubs cl x hx)).trans_eq (sum_union ds)

theorem Split.total (h : Split G r N A B S) (hc : ∀ x, 0 < c x)
    (hw : ∀ x, 0 < w x) : totalCost G c w r N ≤ price w N * price c S +
      totalCost G c w r A + totalCost G c w r B := by
  have costS : ∑ x ∈ S,w x * price c (hubs G N r.val x) ≤ price w S * price c S := by
    unfold price
    rw [sum_mul]
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x).le
    apply price_mono hc
    intro v m
    obtain ⟨vn,p⟩ := hubs_mem.mp m
    by_contra vs
    exact (h.first x hx v (mem_sdiff.mpr ⟨vn,vs⟩)).not_ge (mem_filter.mp p.left).2
  have costA := h.side_cost hc hw (subset_union_left.trans h.inside.2) h.closeA
  have costB := h.side_cost hc hw (subset_union_right.trans h.inside.2) h.closeB
  have mass : price w N = price w S + (price w A + price w B) := by
    rw [h.cover]
    unfold price
    rw [sum_union h.ds,sum_union h.sides]
  unfold totalCost at *
  rw [show ∑ x ∈ N,w x * price c (hubs G N r.val x) =
    ∑ x ∈ S ∪ (A ∪ B),w x * price c (hubs G N r.val x) from
      congrArg (fun t => ∑ x ∈ t,w x * price c (hubs G N r.val x)) h.cover,
    sum_union h.ds,sum_union h.sides,mass]
  linarith only [costS,costA,costB]

end HubLabels
