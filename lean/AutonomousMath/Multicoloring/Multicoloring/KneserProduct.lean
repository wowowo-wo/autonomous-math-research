import Multicoloring.KneserVertex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A product of Kneser graphs satisfies the incidence conditions when r ≥ 3. -/

namespace Multicoloring.Kneser
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ} {d : I → ℕ}

private theorem fill (hr : 3 ≤ r) (t s : Vertex r d) (J H : Finset (Points r d))
    (hj : ∃ v : Vertex r d, J ⊆ v.val) (hh : H ⊆ t.val ∪ s.val) (dis : Disjoint J H) :
    ∃ u : Vertex r d, J ⊆ u.val ∧ Disjoint u.val H := by
  obtain ⟨v,hj⟩ := hj
  apply extend_avoiding _ _ dis
  · intro i
    exact (card_le_card (filter_subset_filter _ hj)).trans (v.property i).le
  intro i
  have h := card_le_card (filter_subset_filter (fun x => x.1 = i) hh)
  rw [filter_union] at h
  have b := h.trans (card_union_le _ _)
  rw [t.property, s.property] at b
  have := Nat.mul_le_mul_right (d i) hr
  omega

private theorem choose_part (hr : 3 ≤ r) (t s : Vertex r d) (J : Finset (Points r d))
    (hj : J ⊆ t.val) (dis : Disjoint J s.val) :
    ∃ u : Vertex r d, u.val ∩ t.val = J ∧ Disjoint u.val s.val := by
  obtain ⟨u,hu,hd⟩ := fill hr t s J ((t.val \ J) ∪ s.val) ⟨t,hj⟩
    (union_subset_union sdiff_subset (Subset.refl _)) (by
      rw [disjoint_union_right]
      exact ⟨disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 hx, dis⟩)
  rw [disjoint_union_right] at hd
  refine ⟨u, Subset.antisymm ?_ (subset_inter hu hj), hd.2⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  exact by_contra fun hn => disjoint_left.mp hd.1 a (mem_sdiff.mpr ⟨b,hn⟩)

omit [Fintype I] in
private theorem labels_ne [Nonempty I] (hd : ∀ i, 0 < d i) (s : Vertex r d) :
    s.val.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (card_pos.mp ((s.property i).symm ▸ hd i)).mono (filter_subset _ _)

private theorem extend_cover [Nonempty I] (hd : ∀ i, 0 < d i)
    (n : ℕ) (C : Finset (Vertex r d)) (hc : C.card + n = r)
    (hp : (↑C : Set (Vertex r d)).Pairwise (fun i j => Disjoint i.val j.val)) :
    ∃ D : Finset (Vertex r d), D.card = r ∧
      (↑D : Set (Vertex r d)).Pairwise (fun i j => Disjoint i.val j.val) ∧
      C ⊆ D ∧ ∀ a, ∃ i ∈ D, a ∈ i.val := by
  induction n generalizing C
  all_goals
    let b := C.biUnion Subtype.val
    have size (i : I) : (b.filter fun x => x.1 = i).card = C.card * d i := by
      unfold b
      rw [filter_biUnion, card_biUnion]
      · exact sum_const_nat (fun x _ => x.property i)
      · intro x hx y hy hne
        exact (hp hx hy hne).mono (filter_subset _ _) (filter_subset _ _)
  case zero =>
    rw [Nat.add_zero] at hc
    refine ⟨C,hc,hp,Subset.refl _,?_⟩
    intro a
    have eq := eq_of_subset_of_card_le
      (filter_subset_filter (fun x => x.1 = a.1) (subset_univ b))
      (by rw [size, hc, block_size])
    have h : a ∈ b := (mem_filter.mp (show a ∈ b.filter (fun x => x.1 = a.1) by
      rw [eq]; simp)).1
    exact mem_biUnion.mp h
  case succ n ih =>
    obtain ⟨u,_,hu⟩ := extend_avoiding ∅ b (by simp) (by simp) (fun i => by
      rw [size, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega))
    have dis (x : Vertex r d) (hx : x ∈ C) : Disjoint u.val x.val :=
      hu.mono_right (fun a ha => mem_biUnion.mpr ⟨x,hx,ha⟩)
    have hn : u ∉ C := fun h => (labels_ne hd u).ne_empty (disjoint_self.mp (dis u h))
    have pair : (↑(insert u C) : Set (Vertex r d)).Pairwise
        (fun i j => Disjoint i.val j.val) := by
      rw [coe_insert]
      intro x hx y hy ne
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · exact (ne rfl).elim
      · exact dis _ hy
      · exact (dis _ hx).symm
      · exact hp hx hy ne
    obtain ⟨D,hD,pD,sub,cover⟩ := ih (insert u C) (by rw [card_insert_of_notMem hn]; omega) pair
    exact ⟨D,hD,pD,(subset_insert _ _).trans sub,cover⟩

private theorem realize_part (hr : 3 ≤ r) (t : Vertex r d) (J : Finset (Points r d))
    (hj : J ⊆ t.val) : ∃ s : Vertex r d, s.val ∩ t.val = J := by
  obtain ⟨s,hs,hd⟩ := fill hr t t J (t.val \ J) ⟨t,hj⟩
    (sdiff_subset.trans subset_union_left)
    (disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 hx)
  refine ⟨s, Subset.antisymm ?_ (subset_inter hs hj)⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  exact by_contra fun hn => disjoint_left.mp hd a (mem_sdiff.mpr ⟨b,hn⟩)

private theorem repart (s u t : Vertex r d) (h : Disjoint s.val u.val) :
    ∃ v w : Vertex r d, Disjoint v.val w.val ∧ v.val ∪ w.val = s.val ∪ u.val ∧
      Disjoint w.val t.val := by
  let A := s.val ∪ u.val
  have size (i : I) : (A.filter fun x => x.1 = i).card = d i + d i := by
    unfold A
    rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)),
      s.property,u.property]
  have diff (a b : Finset (Points r d)) (sub : b ⊆ a) (i : I) :
      ((a \ b).filter fun x => x.1 = i).card =
      (a.filter fun x => x.1 = i).card - (b.filter fun x => x.1 = i).card := by
    rw [← card_sdiff_of_subset (filter_subset_filter (fun x => x.1 = i) sub)]
    congr 1
    ext; simp; tauto
  obtain ⟨v,hv,dis⟩ := extend_avoiding (A ∩ t.val) (univ \ A)
    (disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).1)
    (fun i => (card_le_card (filter_subset_filter _ inter_subset_right)).trans (t.property i).le)
    (fun i => by
      have hle := card_le_card (filter_subset_filter (fun x => x.1 = i) (subset_univ A))
      rw [size,block_size] at hle
      rw [diff _ _ (subset_univ A),block_size,size]
      omega)
  have sub : v.val ⊆ A := fun x hx => by_contra fun hn =>
    disjoint_left.mp dis hx (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  refine ⟨v,⟨A \ v.val,fun i => by rw [diff _ _ sub,size,v.property]; omega⟩,
    disjoint_left.mpr (fun x hx hz => (mem_sdiff.mp hz).2 hx), union_sdiff_of_subset sub,?_⟩
  exact disjoint_left.mpr fun x hx ht =>
    (mem_sdiff.mp hx).2 (hv (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,ht⟩))

noncomputable def productDesign [Nonempty I] (hr : 3 ≤ r) (d : I → ℕ)
    (hd : ∀ i, 0 < d i) : Design (Points r d) (Vertex r d) r where
  labels := Subtype.val
  realize := realize_part hr
  avoid t u a ha hb := choose_part hr t u {a} (singleton_subset_iff.mpr ha)
    (disjoint_singleton_left.mpr hb)
  mate := by
    intro t s s' he
    have same : t.val \ s.val = t.val \ s'.val := by
      ext x
      have h := congrArg (fun S : Finset (Points r d) => x ∈ S) he
      simp only [mem_sdiff, mem_inter, eq_iff_iff] at h ⊢
      tauto
    obtain ⟨u,hu,h⟩ := fill hr s s' (t.val \ s.val) (s.val ∪ s'.val)
      ⟨t,sdiff_subset⟩ (Subset.refl _) (by
        rw [disjoint_union_right]
        constructor
        · exact disjoint_left.mpr fun x hx => (mem_sdiff.mp hx).2
        · rw [same]
          exact disjoint_left.mpr fun x hx => (mem_sdiff.mp hx).2)
    rw [disjoint_union_right] at h
    refine ⟨u,h.1.symm,h.2.symm,?_,?_⟩
    · intro x hx
      exact mem_union.mpr (or_iff_not_imp_left.mpr fun hn => hu (mem_sdiff.mpr ⟨hx,hn⟩))
    · rw [same] at hu
      intro x hx
      exact mem_union.mpr (or_iff_not_imp_left.mpr fun hn => hu (mem_sdiff.mpr ⟨hx,hn⟩))
  split := by
    intro t J L hj hl h
    obtain ⟨s,hs⟩ := realize_part hr t J hj
    have dis : Disjoint L s.val := disjoint_left.mpr fun x hx hxs =>
      disjoint_right.mp h hx (hs ▸ mem_inter.mpr ⟨hxs,hl hx⟩)
    obtain ⟨u,hu,hu'⟩ := choose_part hr t s L hl dis
    exact ⟨s,u,hs,hu,hu'.symm⟩
  cover := by
    intro s u h
    have ne : s ≠ u := by
      rintro rfl
      exact (labels_ne hd s).ne_empty (disjoint_self.mp h)
    obtain ⟨C,hc,hp,sub,full⟩ := extend_cover hd (r-2) {s,u}
      (by rw [card_pair ne]; omega) (by
        intro x hx y hy xy
        simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact (xy rfl).elim
        · exact h
        · exact h.symm
        · exact (xy rfl).elim)
    exact ⟨C,hc,hp,sub (by simp),sub (by simp),full⟩
  ne := labels_ne hd
  separate := by
    intro a b ne
    have small (x : Points r d) (i : I) :
        (({x} : Finset (Points r d)).filter fun y => y.1 = i).card ≤ d i :=
      (card_filter_le _ _).trans (by rw [card_singleton]; exact hd i)
    obtain ⟨t,ht,dis⟩ := extend_avoiding {a} {b} (by simp [ne]) (small a)
      (fun i => by
        have h := Nat.mul_le_mul_right (d i) hr
        have := small b i
        omega)
    exact ⟨t,ht (by simp),disjoint_singleton_right.mp dis⟩
  repartition := repart

end Multicoloring.Kneser
