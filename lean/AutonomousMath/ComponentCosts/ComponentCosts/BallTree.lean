import ComponentCosts.Costs
namespace ComponentCosts.Observations
def HasTree {X I : Type} [MetricSpace X] (R : I → Set X) (n : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (x y : L → X) (j : L → I), Fintype.card L ≤ n ∧
    (∀ l, x l ∈ R (j l) ∧ y l ∈ R (j l)) ∧
    ∀ i, ∀ a ∈ R i, ∀ b ∈ R i, ∀ E : X → X → Prop, Equivalence E →
      (∀ l, R (j l) ⊆ R i → dist (x l) (y l) ≤ dist a b → E (x l) (y l)) → E a b

open scoped Classical

variable {X I : Type} [MetricSpace X] [Fintype X] [Fintype I] (R : I → Set X)

/-- Join each point except the first to a nearest earlier point.
Each such edge is assigned to a smallest observed ball containing it. -/
theorem ball_tree (tri : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    (balls : ∀ i, ∃ c r, R i = Metric.closedBall c r) (full : ∃ i, R i = Set.univ)
    [Nonempty X] : HasTree R (Fintype.card X - 1) := by
  choose c r hc using balls
  have mem (i : I) (x : X) : x ∈ R i ↔ dist x (c i) ≤ r i := by
    rw [hc, Metric.mem_closedBall]
  have diam (i : I) {x y : X} (hx : x ∈ R i) (hy : y ∈ R i) : dist x y ≤ r i := by
    apply (tri x (c i) y).trans
    rw [dist_comm (c i) y]
    exact max_le ((mem i x).mp hx) ((mem i y).mp hy)
  have close (i : I) {x y : X} (hx : x ∈ R i) (h : dist x y ≤ r i) : y ∈ R i := by
    apply (mem i y).mpr
    apply (tri y x (c i)).trans
    rw [dist_comm y x]
    exact max_le h ((mem i x).mp hx)
  let num (x : X) := (Fintype.equivFin X x).val
  let early (x : X) := ∃ y, num y < num x
  let L := {x // early x}
  have size : Fintype.card L ≤ Fintype.card X - 1 := by
    obtain ⟨x,_,hx⟩ := Finset.univ.exists_min_image num Finset.univ_nonempty
    have hn : ¬ early x := by
      rintro ⟨y,hy⟩
      exact (hx y (Finset.mem_univ _)).not_gt hy
    have h : Fintype.card L < Fintype.card X := Fintype.card_subtype_lt hn
    omega
  have near (l : L) : ∃ y, num y < num l.val ∧
      ∀ z, num z < num l.val → dist l.val y ≤ dist l.val z := by
    let S := Finset.univ.filter fun y => num y < num l.val
    obtain ⟨z,hz⟩ := l.property
    obtain ⟨y,hy,h⟩ := S.exists_min_image (dist l.val)
      ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
    exact ⟨y,(Finset.mem_filter.mp hy).2,
      fun w hw => h w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)⟩
  choose y prior best using near
  obtain ⟨k,hk⟩ := full
  have small (l : L) : ∃ j, (l.val ∈ R j ∧ y l ∈ R j) ∧
      ∀ i, l.val ∈ R i → y l ∈ R i → R j ⊆ R i := by
    let S := Finset.univ.filter fun j => l.val ∈ R j ∧ y l ∈ R j
    obtain ⟨j,hj,h⟩ := S.exists_min_image r ⟨k,by simp [S,hk]⟩
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨j,hj',?_⟩
    intro i hi hi' z hz
    exact close i hi ((diam j hj'.1 hz).trans
      (h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hi'⟩)))
  choose j ends least using small
  refine ⟨L,inferInstance,Subtype.val,y,j,size,ends,?_⟩
  intro i a ha b hb E eq useEdge
  suffices H : ∀ n : ℕ, ∀ u v, num u + num v = n → u ∈ R i → v ∈ R i →
      dist u v ≤ dist a b → E u v from H _ a b rfl ha hb le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have step (u v : X) (hn : num u + num v = n) (hu : u ∈ R i) (hv : v ∈ R i)
        (hd : dist u v ≤ dist a b) (hlt : num v < num u) : E u v := by
      let l : L := ⟨u, v, hlt⟩
      have h : dist u (y l) ≤ dist u v := best l v hlt
      have hy := close i hu (h.trans (diam i hu hv))
      have he : E u (y l) := useEdge l (least l i hu hy) (h.trans hd)
      have hp : num (y l) < num u := prior l
      refine eq.trans he (ih (num (y l) + num v) (by omega) _ _ rfl hy hv ?_)
      apply (tri (y l) u v).trans
      rw [dist_comm (y l) u]
      exact max_le (h.trans hd) hd
    intro u v hn hu hv hd
    rcases lt_trichotomy (num u) (num v) with h|h|h
    · exact eq.symm (step v u (by omega) hv hu (by rwa [dist_comm]) h)
    · have e : u = v := (Fintype.equivFin X).injective (Fin.ext h)
      exact e ▸ eq.refl u
    · exact step u v hn hu hv hd h

end ComponentCosts.Observations
