import LevelTrees.UpperParts

/-! # Completing the demands by merging components -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {d : Table V} {r : V → ℝ}
  {E B : Edges V} {x y : V} {f : V → V}

private theorem merge (hd : Metric d) (hr : ∀ i, 0 ≤ r i) (a : Roots E r f)
    (sep : f x ≠ f y) (order : r (f x) ≤ r (f y)) (low : d x y ≤ r x) :
    ∃ g, Roots (insert (x,y) E) r g ∧
      length d (insert (x,y) E) + payment r g ≤ length d E + payment r f := by
  let g (u) := if f u = f x then f y else f u
  have h : Roots (insert (x,y) E) r g := by
    refine ⟨?_,?_,?_⟩
    · intro u
      have sub : E ⊆ insert (x,y) E := subset_insert _ _
      unfold g
      by_cases eq : f u = f x
      · rw [ite_eq_left eq]
        exact (((a.eq.mpr eq).mono sub).trans (Joined.insert _ _ _)).trans ((a.own y).mono sub)
      rw [ite_eq_right eq]
      exact (a.own u).mono sub
    · intro e he
      rcases mem_insert.mp he with rfl|mem
      · simp [g]
      simp only [g,a.stable _ mem]
    · intro u
      have b := a.high u
      unfold g
      by_cases eq : f u = f x
      · rw [ite_eq_left eq]
        exact b.trans (eq ▸ order)
      rwa [ite_eq_right eq]
  have sub : univ.image g ⊆ (univ.image f).erase (f x) := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    by_cases eq : f u = f x
    · simp only [g,ite_eq_left eq]
      exact mem_erase.mpr ⟨sep.symm,mem_image_of_mem _ (mem_univ y)⟩
    simp only [g,ite_eq_right eq]
    exact mem_erase.mpr ⟨eq,mem_image_of_mem _ (mem_univ u)⟩
  have pay : payment r g + r (f x) ≤ payment r f := by
    unfold payment
    rw [← sum_erase_add _ r (mem_image_of_mem f (mem_univ x))]
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hr _)) _
  exact ⟨g,h,by linarith only [pay,low,a.high x,length_insert hd E x y]⟩

private theorem repair (hd : Metric d) (hr : ∀ i, 0 ≤ r i) (a : Roots E r f)
    (bound : ∀ e ∈ B, d e.1 e.2 ≤ min (r e.1) (r e.2)) :
    ∃ F g, Roots F r g ∧ Serves F B ∧ length d F + payment r g ≤ length d E + payment r f := by
  induction B using Finset.induction_on with
  | empty => exact ⟨E,f,a,by simp [Serves],le_rfl⟩
  | @insert e T _ ih =>
    obtain ⟨F,g,b,serve,le⟩ := ih (fun j hj => bound _ (mem_insert_of_mem hj))
    obtain ⟨x,y⟩ := e
    have l : d x y ≤ min (r x) (r y) := bound _ (mem_insert_self _ _)
    by_cases sep : g x = g y
    · refine ⟨F,g,b,?_,le⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · exact b.eq.mpr sep
      exact serve _ mem
    rcases le_total (r (g x)) (r (g y)) with h|h
    · obtain ⟨g',a',l'⟩ := merge hd hr b sep h (l.trans (min_le_left _ _))
      refine ⟨_,g',a',?_,l'.trans le⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · exact Joined.insert _ _ _
      exact (serve _ mem).mono (subset_insert _ _)
    obtain ⟨g',a',l'⟩ := merge hd hr b (Ne.symm sep) h
      ((hd.symm y x).trans_le (l.trans (min_le_right _ _)))
    refine ⟨_,g',a',?_,l'.trans le⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|mem
    · exact (Joined.insert _ _ _).symm
    exact (serve _ mem).mono (subset_insert _ _)

theorem opt_le_potential (hd : Metric d) (lab : Labels d B r) :
    opt d B ≤ potential d r := by
  obtain ⟨⟨E,f⟩,a,eq⟩ := (potential_best d r).1
  obtain ⟨F,g,_,serve,le⟩ := repair hd lab.nonneg a lab.bound
  have nn : 0 ≤ payment r g := sum_nonneg fun _ _ => lab.nonneg _
  exact ((opt_best d B).2 _ serve).trans ((le_add_of_nonneg_right nn).trans (le.trans_eq eq))

end
end LevelTrees.Upper
