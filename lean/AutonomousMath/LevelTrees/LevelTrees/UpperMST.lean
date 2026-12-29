import LevelTrees.UpperCuts
import LevelTrees.ClosureMST

/-! # Capping the edges of any minimizing tree -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {d : Table V} {A : Finset V}
  {E H : Edges V} {x y : V} {b : ℝ}

private theorem replace {e : V × V} (h : Span E A) (he : e ∈ E)
    (hx : x ∈ A) (hy : y ∈ A)
    (sep : ¬ (Joined (E.erase e) e.1 x ↔ Joined (E.erase e) e.1 y)) :
    Span (insert (x,y) (E.erase e)) A := by
  let G := E.erase e
  let T := insert (x,y) G
  have sub : G ⊆ T := subset_insert _ _
  have other (u) (hu : u ∈ A) (no : ¬ Joined G e.1 u) : Joined G e.2 u := by
    rw [h.side_union he] at hu
    exact (side_mem.mp ((mem_union.mp hu).resolve_left fun m => no (side_mem.mp m).2)).2
  have j : Joined T e.1 e.2 := by
    have edge : Joined T x y := Joined.insert _ _ _
    by_cases lx : Joined G e.1 x
    · have ry := other _ hy (fun ly => sep (iff_of_true lx ly))
      exact ((lx.mono sub).trans edge).trans (ry.mono sub).symm
    have ly : Joined G e.1 y := by
      by_contra ny
      exact sep (iff_of_false lx ny)
    exact ((ly.mono sub).trans edge.symm).trans ((other _ hx lx).mono sub).symm
  refine ⟨?_,fun _ hu _ hv => (h.join _ hu _ hv).of_map ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨hx,hy⟩
    exact h.inside _ (mem_erase.mp ha).2
  intro a ha
  by_cases eq : a = e
  · subst a
    exact j
  exact Joined.edge (sub (mem_erase.mpr ⟨eq,ha⟩))

private theorem shrink {e : V × V} (he : e ∈ E) (nh : e ∉ H) :
    (E.erase e \ H).card < (E \ H).card := by
  apply card_lt_card
  have sub : E.erase e \ H ⊆ E \ H := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_erase.mp u).2,v⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨e,mem_sdiff.mpr ⟨he,nh⟩,fun m => notMem_erase _ _ (mem_sdiff.mp m).1⟩

private theorem shrink_swap {e g : V × V} (he : e ∈ E) (nh : e ∉ H) (ng : g ∉ E) :
    (E \ insert e (H.erase g)).card < (E \ H).card := by
  apply lt_of_le_of_lt _ (shrink he nh)
  apply card_le_card
  intro x hx
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  have ne : x ≠ e := fun eq => n (mem_insert.mpr (.inl eq))
  have ne' : x ≠ g := fun eq => ng (eq ▸ m)
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,m⟩,fun t => n (mem_insert_of_mem
    (mem_erase.mpr ⟨ne',t⟩))⟩

variable [Fintype V]

private theorem cap_minimal (hd : Metric d) (hb : 0 ≤ b) (h : Span E A)
    (best : length d E = mst d A) (s : Span H A) :
    length (cap d b) E ≤ length (cap d b) H := by
  have hc := hd.capped hb
  induction n : (E \ H).card using Nat.strong_induction_on generalizing E H with
  | ind n ih =>
    by_cases sub : E ⊆ H
    · exact length_mono hc sub
    obtain ⟨⟨x,y⟩,he,nh⟩ := not_subset.mp sub
    have drop (w : Table V) : length w (E.erase (x,y)) + w x y = length w E :=
      sum_erase_add E (fun e => w e.1 e.2) he
    by_cases alt : Joined (E.erase (x,y)) x y
    · have smaller := h.erase_of_redundant (e := (x,y)) alt
      have least := (mst_best d A).2 _ smaller
      have old : length d (E.erase (x,y)) = mst d A := by
        linarith only [drop d,best,hd.nn x y,least]
      have recu := ih _ ((shrink he nh).trans_eq n) smaller old s rfl
      have le : cap d b x y ≤ d x y := min_le_left _ _
      linarith only [le,drop (cap d b),drop d,old,best,recu]
    let c (u) := decide (Joined (E.erase (x,y)) x u)
    have sep : c x ≠ c y := fun a => alt ((decide_eq_decide.mp a).mp (Joined.refl _ _))
    obtain ⟨hx,hy⟩ := h.inside _ he
    obtain ⟨⟨u,v⟩,hg,cut,nextH⟩ := exchange_span s hx hy c sep
    have diff : ¬ (Joined (E.erase (x,y)) x u ↔ Joined (E.erase (x,y)) x v) :=
      fun eq => cut (decide_eq_decide.mpr eq)
    have ng : (u,v) ∉ E := by
      intro mem
      have ne : (u,v) ≠ (x,y) := fun eq => nh (eq ▸ hg)
      exact diff ((Joined.pair (mem_erase.mpr ⟨ne,mem⟩)).reach_iff _)
    obtain ⟨hu,hv⟩ := s.inside _ hg
    have nextE := replace h he hu hv diff
    have raw : d x y ≤ d u v := by
      linarith only [(mst_best d A).2 _ nextE,length_insert hd (E.erase (x,y)) u v,
        drop d,best]
    have clipped : cap d b x y ≤ cap d b u v := min_le_min_right b raw
    have recu := ih _ ((shrink_swap he nh ng).trans_eq n) h best nextH rfl
    have saved : length (cap d b) (H.erase (u,v)) + cap d b u v = length (cap d b) H :=
      sum_erase_add H (fun e => cap d b e.1 e.2) hg
    exact recu.trans (by linarith only [saved,clipped,length_insert hc (H.erase (u,v)) x y])

/-- The edges of an uncapped minimum spanning tree still minimize
the total weight when each edge weight is truncated at b. -/
theorem Span.cap_mst (h : Span E A) (hd : Metric d) (hb : 0 ≤ b)
    (best : length d E = mst d A) :
    length (cap d b) E = mst (cap d b) A := by
  obtain ⟨H,s,eq⟩ := (mst_best (cap d b) A).1
  exact le_antisymm ((cap_minimal hd hb h best s).trans_eq eq) ((mst_best _ _).2 E h)

end
end LevelTrees.Upper
