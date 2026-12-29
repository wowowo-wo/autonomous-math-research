import LevelTrees.UpperTour

/-! # Shortcutting through the points of a level -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {d : Table V} {E F : Edges V} {x y z : V}
  {A B C : Finset V} {r s : ℝ}

theorem Span.connect (p : Span E A) (q : Span F B) (hx : x ∈ A) (hy : y ∈ B) :
    Span (insert (x,y) (E ∪ F)) (A ∪ B) := by
  let T := insert (x,y) (E ∪ F)
  have sub : E ∪ F ⊆ T := subset_insert _ _
  have anchor (v) (hv : v ∈ A ∪ B) : Joined T x v := by
    rcases mem_union.mp hv with h|h
    · exact (p.join _ hx _ h).mono (subset_union_left.trans sub)
    exact (Joined.insert _ _ _).trans ((q.join _ hy _ h).mono (subset_union_right.trans sub))
  refine ⟨?_,fun _ hu _ hv => (anchor _ hu).symm.trans (anchor _ hv)⟩
  intro e he
  rcases mem_insert.mp he with rfl|h
  · exact ⟨mem_union_left _ hx,mem_union_right _ hy⟩
  rcases mem_union.mp h with l|r
  · exact ⟨mem_union_left _ (p.inside _ l).1,mem_union_left _ (p.inside _ l).2⟩
  exact ⟨mem_union_right _ (q.inside _ r).1,mem_union_right _ (q.inside _ r).2⟩

def Shortcut (d : Table V) (x y : V) (A : Finset V) (s : ℝ) :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ E, Span E A ∧ d x a + length d E + d b y ≤ s

theorem Shortcut.join (hd : Metric d) (p : Shortcut d x y A r) (q : Shortcut d y z B s) :
    Shortcut d x z (A ∪ B) (r+s) := by
  obtain ⟨a,ha,b,hb,E,sp,b1⟩ := p
  obtain ⟨c,hc,e,he,F,sq,b2⟩ := q
  exact ⟨a,mem_union_left _ ha,e,mem_union_right _ he,_,sp.connect sq hb hc,by
    linarith only [b1,b2,length_insert hd (E ∪ F) b c,length_union hd E F,hd.tri b y c]⟩

theorem Tour.shortcut (hd : Metric d) (p : Tour d x y A r) (sub : C ⊆ A) (ne : C.Nonempty) :
    Shortcut d x y C r := by
  induction p generalizing C with
  | mark u =>
    have eq : C = {u} := by
      obtain ⟨v,hv⟩ := ne
      have e := mem_singleton.mp (sub hv)
      exact Subset.antisymm sub (singleton_subset_iff.mpr (e ▸ hv))
    rw [eq]
    have span : Span ∅ {u} := by
      refine ⟨by simp,?_⟩
      intro i hi j hj
      rw [mem_singleton.mp hi, mem_singleton.mp hj]
      exact Joined.refl _ _
    exact ⟨u,mem_singleton_self _,u,mem_singleton_self _,∅,span,by simp [length,hd.diag]⟩
  | step => exact False.elim (ne.ne_empty (subset_empty.mp sub))
  | @join u v w L R i j q q' ih ih' =>
    by_cases subL : C ⊆ L
    · obtain ⟨a,ha,b,hb,E,sp,bd⟩ := ih subL ne
      exact ⟨a,ha,b,hb,E,sp,by linarith only [q'.distance hd,hd.tri b v w,bd]⟩
    by_cases subR : C ⊆ R
    · obtain ⟨a,ha,b,hb,E,sp,bd⟩ := ih' subR ne
      exact ⟨a,ha,b,hb,E,sp,by linarith only [q.distance hd,hd.tri u v a,bd]⟩
    obtain ⟨a,ha,na⟩ := not_subset.mp subR
    obtain ⟨b,hb,nb⟩ := not_subset.mp subL
    have p₁ := ih (C := C ∩ L) inter_subset_right
      ⟨a,mem_inter.mpr ⟨ha,(mem_union.mp (sub ha)).resolve_right na⟩⟩
    have p₂ := ih' (C := C ∩ R) inter_subset_right
      ⟨b,mem_inter.mpr ⟨hb,(mem_union.mp (sub hb)).resolve_left nb⟩⟩
    have total := p₁.join hd p₂
    rwa [← inter_union_distrib_left,inter_eq_left.mpr sub] at total

theorem Tour.restrict (hd : Metric d) (p : Tour d x y A r) (sub : C ⊆ A) :
    ∃ F, Span F C ∧ length d F ≤ r := by
  by_cases ne : C.Nonempty
  · obtain ⟨a,_,b,_,F,sp,l⟩ := p.shortcut hd sub ne
    exact ⟨F,sp,by linarith only [hd.nn x a,hd.nn b y,l]⟩
  rw [not_nonempty_iff_eq_empty.mp ne]
  refine ⟨∅,⟨by simp,by simp⟩,?_⟩
  simpa [length] using (hd.nn x y).trans (p.distance hd)

end
end LevelTrees.Upper
