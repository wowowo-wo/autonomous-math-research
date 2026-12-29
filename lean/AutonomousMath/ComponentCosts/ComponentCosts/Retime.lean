import ComponentCosts.Vertex
import Mathlib.Data.Finset.Max

/-! The order of the distances can change. Only comparisons between
births and deadlines on unpaid demands matter. -/

namespace ComponentCosts.Gadget

open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] (R : I → Set X)
    (D E : X → X → ℝ) {q : ℝ} (K : Type) [Field K] (d r : ℕ)

/-- A pair observed as a range by itself already forces its own
relations. Its other deadlines need no comparison. -/
theorem retime (hq : 1 ≤ q)
    (enn : ∀ x y, 0 ≤ E x y) (es : ∀ x y, E x y = E y x) (ez : ∀ x, E x x = 0)
    (good : ∀ x y, (∃ i, R i = {x,y}) ∨ ∀ u v, D u v ≤ q*D x y → E u v ≤ q*E x y)
    (test : Test R D q K d r) : Test R E q K d r := by
  obtain ⟨L,fin,j,s,v,cost,_,valid,covered⟩ := test
  let F (l : L) := Finset.univ.filter fun p : X × X =>
    p.1 ∈ R (j l) ∧ p.2 ∈ R (j l) ∧ D p.1 p.2 ≤ s l
  let T (l : L) := insert (0 : ℝ) ((F l).image fun e => E e.1 e.2)
  have ne (l : L) : (T l).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let t (l : L) := (T l).max' (ne l)
  have bound (l : L) (b : ℝ) (hb : 0 ≤ b)
      (h : ∀ x ∈ R (j l), ∀ y ∈ R (j l), D x y ≤ s l → E x y ≤ b) : t l ≤ b := by
    apply Finset.max'_le
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hb
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,hx,hy,hD⟩ := Finset.mem_filter.mp hxy
    exact h x hx y hy hD
  refine ⟨L,fin,j,t,v,cost,fun l => Finset.le_max' (T l) 0 (Finset.mem_insert_self _ _),
    ?_,?_⟩
  · intro l P hP
    apply valid l
    intro x hx y hy hxy
    apply hP x hx y hy
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy,hxy⟩,rfl⟩)
  · intro i x hx y hy w P hP
    have h0 := mul_nonneg (zero_le_one.trans hq) (enn x y)
    rcases good x y with ⟨p,hp⟩ | comp
    · apply covered p x (by simp [hp]) y (by simp [hp]) w P
      intro l hl _
      have hsub : R p ⊆ R i := by
        rw [hp]
        exact Set.insert_subset_iff.mpr ⟨hx,Set.singleton_subset_iff.mpr hy⟩
      apply hP l (Set.Subset.trans hl hsub)
      apply bound l _ h0
      intro u hu z hz _
      have hu' := hl hu
      have hz' := hl hz
      have h1 := le_mul_of_one_le_left (enn x y) hq
      simp only [hp,Set.mem_insert_iff,Set.mem_singleton_iff] at hu' hz'
      rcases hu' with rfl | rfl <;> rcases hz' with rfl | rfl
      · rwa [ez]
      · exact h1
      · rw [es]
        exact h1
      · rwa [ez]
    · apply covered i x hx y hy w P
      intro l hl hs
      exact hP l hl (bound l _ h0 (fun u _ z _ hz => comp u z (hz.trans hs)))

end ComponentCosts.Gadget
