import LevelTrees.UpperCuts

/-! # Open tours and shortcutting -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {d : Table V} {E F : Edges V} {x y z : V}
  {A B C : Finset V} {r s : ℝ}

/-- A tour goes from x to y, visits all of A, and has total length c.
Only the stops that matter for coverage are recorded. -/
inductive Tour (d : Table V) : V → V → Finset V → ℝ → Prop
  | mark (x : V) : Tour d x x {x} 0
  | step (x y : V) : Tour d x y ∅ (d x y)
  | join {x y z : V} {A B : Finset V} {r s : ℝ} : Tour d x y A r → Tour d y z B s → Tour d x z (A ∪ B) (r+s)

theorem Tour.distance (hd : Metric d) (h : Tour d x y A r) : d x y ≤ r := by
  induction h with
  | mark x => exact (hd.diag x).le
  | step => exact le_rfl
  | join _ _ h₁ h₂ => exact (hd.tri _ _ _).trans (add_le_add h₁ h₂)

theorem Tour.detour {a : V} (h : Tour d x y A r) (ha : a ∈ A) (q : Tour d a a B s) :
    Tour d x y (A ∪ B) (r+s) := by
  induction h with
  | mark x =>
    rw [mem_singleton.mp ha] at q
    exact (Tour.mark x).join q
  | step => simp at ha
  | @join u v w L R i j p p' ih ih' =>
    rcases mem_union.mp ha with l|rr
    · rw [union_right_comm, add_right_comm]
      exact (ih l).join p'
    · rw [union_assoc, add_assoc]
      exact p.join (ih' rr)

private theorem merge_case (hd : Metric d) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ A) (h : y ∈ A ∪ B)
    (openA : ∀ u ∈ A, ∀ v ∈ A, ∃ c, Tour d u v A c ∧ c + d u v ≤ 2 * length d E)
    (openB : ∀ u ∈ B, ∀ v ∈ B, ∃ c, Tour d u v B c ∧ c + d u v ≤ 2 * length d F) :
    ∃ c, Tour d x y (A ∪ B) c ∧ c + d x y ≤
      2 * (length d E + length d F + d a b) := by
  rcases mem_union.mp h with hy | hy
  · obtain ⟨_,p,hp⟩ := openA _ hx _ hy
    obtain ⟨_,q,hq⟩ := openB _ hb _ hb
    have loop := ((Tour.step a b).join q).join (Tour.step b a)
    rw [empty_union,union_empty] at loop
    exact ⟨_,p.detour ha loop, by linarith only [hp,hq,hd.diag b,hd.symm a b]⟩
  · obtain ⟨_,p,hp⟩ := openA _ hx _ ha
    obtain ⟨_,q,hq⟩ := openB _ hb _ hy
    have w := (p.join (Tour.step a b)).join q
    rw [union_empty] at w
    exact ⟨_,w,by linarith only [hp,hq,hd.tri x a y,hd.tri a b y]⟩

/-- The path between the chosen ends need only be traversed once. -/
theorem Span.open_tour (hd : Metric d) (h : Span E A) (hx : x ∈ A) (hy : y ∈ A) :
    ∃ c, Tour d x y A c ∧ c + d x y ≤ 2 * length d E := by
  induction E using Finset.strongInductionOn generalizing x y A with
  | _ E ih =>
    by_cases ne : E.Nonempty
    · obtain ⟨e,he⟩ := ne
      by_cases alt : Joined (E.erase e) e.1 e.2
      · obtain ⟨c,u,l⟩ := ih _ (erase_ssubset he) (h.erase_of_redundant alt) hx hy
        exact ⟨c,u,l.trans (by gcongr; exact length_mono hd (erase_subset _ _))⟩
      let L := side A (E.erase e) e.1
      let R := side A (E.erase e) e.2
      have join := h.side_union he
      have tot := h.side_lengths he alt d
      have hm := h.inside _ he
      have ha : e.1 ∈ L := side_mem.mpr ⟨hm.1,Joined.refl _ _⟩
      have hb : e.2 ∈ R := side_mem.mpr ⟨hm.2,Joined.refl _ _⟩
      have left (u) (hu : u ∈ L) (v) (hv : v ∈ L) := ih _ (Finset.ssubset_of_subset_of_ssubset (trim_sub _ L) (erase_ssubset he))
        (h.side_span e.1) hu hv
      have right (u) (hu : u ∈ R) (v) (hv : v ∈ R) := ih _ (Finset.ssubset_of_subset_of_ssubset (trim_sub _ R) (erase_ssubset he))
        (h.side_span e.2) hu hv
      rw [join] at hx hy ⊢
      rw [← tot]
      rcases mem_union.mp hx with l|r
      · exact merge_case hd ha hb l hy left right
      · rw [union_comm] at hy ⊢
        rw [add_comm (length _ _),hd.symm e.1 e.2]
        exact merge_case hd hb ha r hy right left
    · rw [not_nonempty_iff_eq_empty.mp ne] at h ⊢
      have eq (i) (hi : i ∈ A) : x = i :=
        (h.join _ hx _ hi).agree (f := id) (by simp)
      have unit : A = {x} := by
        ext i
        exact ⟨fun hi => mem_singleton.mpr (eq _ hi).symm,
          fun hi => (mem_singleton.mp hi).symm ▸ hx⟩
      rw [unit,← eq _ hy]
      exact ⟨0,Tour.mark _,by simp [length,hd.diag]⟩

theorem Span.distance (hd : Metric d) (h : Span E A) (hx : x ∈ A) (hy : y ∈ A) :
    d x y ≤ length d E := by
  obtain ⟨_,t,b⟩ := h.open_tour hd hx hy
  linarith only [t.distance hd,b]

end
end LevelTrees.Upper
