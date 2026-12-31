import Rips.Full
namespace Rips
open Classical Finset
noncomputable section
variable {X : Type} [Fintype X] [MetricSpace X] {m : ℕ}
def F (π : Fin m → X → X) (r : Fin m → ℝ) (t : ℝ) :=
  start X ∪ (univ.filter (fun i => r i ≤ t)).biUnion (added π r)
variable {π : Fin m → X → X} {r : Fin m → ℝ} {s u : Finset X} {t : ℝ} {i j : Fin m}
private theorem mf : s ∈ F π r t ↔ s ∈ start X ∨ ∃ j, r j ≤ t ∧ s ∈ added π r j := by
  simp [F]
private theorem ma : s ∈ added π r i ↔ s ∈ active (π i) (r i) ∨
    ∃ a ∈ prior π r i, s.Nonempty ∧ s ⊆ a ∪ a.image (π i) := by
  simp [added,cone,nonempty_iff_ne_empty]
omit [MetricSpace X] in
private theorem ms : s ∈ start X ↔ ∃ x, s = {x} := by simp [start,eq_comm]

theorem F_mono : Monotone (F π r) := by
  intro a b hab s hs
  rw [mf] at hs ⊢
  exact hs.imp_right fun ⟨j,hj,h⟩ => ⟨j,hj.trans hab,h⟩

theorem F_down (hs : s ∈ F π r t) (hu : u.Nonempty) (sub : u ⊆ s) : u ∈ F π r t := by
  rw [mf] at hs ⊢
  rcases hs with h|⟨j,hj,h⟩
  · obtain ⟨x,rfl⟩ := ms.mp h
    exact Or.inl (ms.mpr ⟨x, (subset_singleton_iff.mp sub).resolve_left hu.ne_empty⟩)
  refine Or.inr ⟨j,hj,ma.mpr ?_⟩
  rcases ma.mp h with a|⟨v,hv,_,hsub⟩
  · obtain ⟨x,hx⟩ := (mem_active.mp a).2
    exact Or.inl (mem_active.mpr ⟨hu,x,sub.trans hx⟩)
  exact Or.inr ⟨v,hv,hu,sub.trans hsub⟩

variable (hlate : ∀ i j, i ≤ j → ∀ x, π j (π i x) = π j x)
  (hearly : ∀ i j, i ≤ j → ∀ x, π i (π j x) = π j x)
  (pos : ∀ i, 0 < r i) (mono : Monotone r)

include pos in
private theorem start_proj (h : s ∈ start X) (π : Fin m → X → X) (i : Fin m) :
    s.image (π i) ∈ active (π i) (r i) := by
  obtain ⟨x,rfl⟩ := ms.mp h
  exact mem_active.mpr ⟨(singleton_nonempty _).image _,x,image_subset_image
    (singleton_subset_iff.mpr (mem_ball.mpr (by rw [dist_self]; exact (pos i).le)))⟩

include hlate mono in
private theorem act_proj (h : s ∈ active (π j) (r j)) (le : j ≤ i) :
    s.image (π i) ∈ active (π i) (r i) := by
  obtain ⟨ne,x,hx⟩ := mem_active.mp h
  refine mem_active.mpr ⟨ne.image _,x,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (hx hz)
  exact mem_image.mpr ⟨w,mem_ball.mpr ((mem_ball.mp hw).trans (mono le)),(hlate j i le w).symm⟩

include hlate pos mono in
private theorem add_proj (h : s ∈ added π r j) (le : j ≤ i) :
    s.image (π i) ∈ active (π i) (r i) := by
  rcases ma.mp h with a|⟨v,hv,ne,sub⟩
  · exact act_proj hlate mono a le
  have hv' : v.image (π i) ∈ active (π i) (r i) := by
    unfold prior at hv
    split at hv
    · exact act_proj hlate mono hv (by rw [Fin.le_def]; simp only; omega)
    exact start_proj pos hv π i
  obtain ⟨x,hx⟩ := (mem_active.mp hv').2
  refine mem_active.mpr ⟨ne.image _,x,Subset.trans ?_ hx⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rcases mem_union.mp (sub hz) with a|b
  · exact mem_image_of_mem _ a
  obtain ⟨w,hw,rfl⟩ := mem_image.mp b
  rw [hlate j i le]
  exact mem_image_of_mem _ hw

include hlate pos in
theorem F_project (strict : StrictMono r) (i : Fin m) (s : Finset X) (hs : s ∈ F π r (r i)) :
    s.image (π i) ∈ active (π i) (r i) := by
  rcases mf.mp hs with h|⟨j,hj,h⟩
  · exact start_proj pos h π i
  exact add_proj hlate pos strict.monotone h (strict.le_iff_le.mp hj)

include hearly in
omit [Fintype X] [MetricSpace X] in
private theorem fixed (le : i ≤ j) (x : X) :
    pre π i (π j x) = π j x ∧ π i (π j x) = π j x := by
  refine ⟨?_,hearly i j le x⟩
  unfold pre
  split
  · rfl
  exact hearly _ j (by rw [Fin.le_def]; simp only; omega) x

include hearly in
private theorem stays (le : i ≤ j) (h : s ∈ active (π j) (r j)) :
    ∀ x ∈ s, pre π i x = x ∧ π i x = x := by
  obtain ⟨y,hy⟩ := (mem_active.mp h).2
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp (hy hx)
  exact fixed hearly le z

include hlate pos mono in
private theorem old (i : Fin m) (h : s ∈ start X ∨ ∃ j < i, s ∈ added π r j) :
    s.image (pre π i) ∈ prior π r i := by
  unfold prior pre
  split
  · rename_i hi
    rw [ite_eq_right (Nat.ne_of_gt hi)]
    rcases h with a|⟨j,hj,a⟩
    · exact start_proj pos a π _
    exact add_proj hlate pos mono a (by rw [Fin.le_def]; simp only; omega)
  · rw [ite_eq_left (by omega : i.val = 0),image_id]
    rcases h with a|⟨j,hj,a⟩
    · exact a
    omega

include hlate hearly pos mono in
theorem F_contiguous (t : ℝ) (i : Fin m) (hi : r i ≤ t) (s : Finset X) (hs : s ∈ F π r t) :
    s.image (pre π i) ∪ s.image (π i) ∈ F π r t := by
  have early (h : s ∈ start X ∨ ∃ j < i, s ∈ added π r j) :
      s.image (pre π i) ∪ s.image (π i) ∈ F π r t := by
    have a := old hlate pos mono i h
    have ne : (s.image (pre π i)).Nonempty := by
      unfold prior at a
      split at a
      · exact (mem_active.mp a).1
      obtain ⟨x,hx⟩ := ms.mp a
      rw [hx]
      exact singleton_nonempty _
    refine mf.mpr (Or.inr ⟨i,hi,ma.mpr (Or.inr ⟨_,a,ne.mono subset_union_left,?_⟩)⟩)
    have eq : π i ∘ pre π i = π i := by
      funext x
      unfold pre
      split
      · rfl
      exact hlate _ i (by rw [Fin.le_def]; simp only; omega) x
    rw [image_image,eq]
  have late (h : ∀ x ∈ s, pre π i x = x ∧ π i x = x) :
      s.image (pre π i) ∪ s.image (π i) ∈ F π r t := by
    rw [image_congr (g := id) (fun x hx => (h x hx).1),image_id,
      image_congr (g := id) (fun x hx => (h x hx).2),image_id,union_idempotent]
    exact hs
  rcases mf.mp hs with a|⟨j,_,a⟩
  · exact early (Or.inl a)
  by_cases lt : j < i
  · exact early (Or.inr ⟨j,lt,a⟩)
  have le := le_of_not_gt lt
  rcases ma.mp a with b|⟨v,hv,ne,sub⟩
  · exact late (stays hearly le b)
  rcases le.eq_or_lt with e|gt
  · subst j
    have fixv : ∀ x ∈ v, pre π i x = x := by
      unfold prior at hv
      unfold pre
      split at hv
      · rename_i hi'
        rw [ite_eq_right (Nat.ne_of_gt hi')]
        intro x hx
        exact (stays hearly le_rfl hv x hx).2
      rw [ite_eq_left (by omega : i.val = 0)]
      exact fun _ _ => rfl
    refine mf.mpr (Or.inr ⟨i,hi,ma.mpr (Or.inr ⟨v,hv,(ne.image _).mono subset_union_left,?_⟩)⟩)
    intro y hy
    rcases mem_union.mp hy with b|b
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp b
      rcases mem_union.mp (sub hx) with c|c
      · rw [fixv x c]
        exact sub hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp c
      rw [(fixed hearly le_rfl z).1]
      exact sub hx
    obtain ⟨x,hx,rfl⟩ := mem_image.mp b
    rcases mem_union.mp (sub hx) with c|c
    · exact mem_union_right _ (mem_image_of_mem _ c)
    obtain ⟨z,_,rfl⟩ := mem_image.mp c
    rw [hearly i i le_rfl]
    exact sub hx
  apply late
  intro x hx
  rcases mem_union.mp (sub hx) with c|c
  · unfold prior at hv
    split at hv
    · exact stays hearly (by rw [Fin.le_def]; simp only; omega) hv x c
    omega
  obtain ⟨z,_,rfl⟩ := mem_image.mp c
  exact fixed hearly le z

end
end Rips
