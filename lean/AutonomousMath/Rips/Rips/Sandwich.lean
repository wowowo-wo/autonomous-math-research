import Rips.Last

namespace Rips
open Classical Finset
variable {m : ℕ} {X : Type} [Fintype X] [MetricSpace X]
  (π : Fin m → X → X) (r : Fin m → ℝ) (t : ℝ)

theorem hull_lower (pos : ∀ i, 0 < r i) (mono : StrictMono r)
    (first : ∀ x y : X, x ≠ y → ∃ j, dist y x ≤ r j ∧
      (∀ i, dist y x ≤ r i → j ≤ i) ∧ r j ≤ 2 * dist y x)
    (s : Finset X) (ne : s.Nonempty) (ball : ∃ x : X, ∀ y ∈ s, dist y x ≤ t/2) :
    s ∈ Hull π r t := by
  obtain ⟨x,hx⟩ := ball
  refine (mem_Hull π r t s).mpr ⟨ne,?_⟩
  have cover (y) (hy : y ∈ s) (e : x ≠ y) : ∃ j, dist y x ≤ r j ∧ r j ≤ t := by
    obtain ⟨j,a,_,b⟩ := first x y e
    exact ⟨j,a,by linarith [hx y hy]⟩
  cases h : last r t with
  | none =>
    rw [proj_none π r t h,level_none π r t h,image_id]
    have sub : s ⊆ {x} := by
      intro y hy
      apply mem_singleton.mpr
      by_contra e
      obtain ⟨j,_,a⟩ := cover y hy (Ne.symm e)
      exact ((last_none r t).mp h j).not_ge a
    have eq : s = {x} := by
      obtain ⟨y,hy⟩ := ne
      have e : y = x := mem_singleton.mp (sub hy)
      exact Subset.antisymm sub (singleton_subset_iff.mpr (e ▸ hy))
    exact mem_image.mpr ⟨x,mem_univ _,eq.symm⟩
  | some i =>
    rw [proj_some π r t i h,level_some π r t i h]
    refine mem_active.mpr ⟨ne.image _,x,image_subset_image ?_⟩
    intro y hy
    apply mem_ball.mpr
    by_cases e : x = y
    · subst y
      rw [dist_self]
      exact (pos i).le
    obtain ⟨j,a,b⟩ := cover y hy e
    exact a.trans (mono.monotone ((last_some r t i).mp h |>.2 j b))

theorem hull_upper (ht : 0 ≤ t) (D : ℝ) (hd : 0 ≤ D)
    (hD : ∀ i x y, π i x = π i y → dist x y ≤ D*r i)
    (s : Finset X) (hs : s ∈ Hull π r t) :
    ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (2*D+2)*t := by
  have a := ((mem_Hull π r t s).mp hs).2
  intro x hx y hy
  cases h : last r t with
  | none =>
    rw [proj_none π r t h,level_none π r t h,image_id] at a
    obtain ⟨z,_,rfl⟩ := mem_image.mp a
    have e : x = y := (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    rw [e,dist_self]
    positivity
  | some i =>
    rw [proj_some π r t i h,level_some π r t i h] at a
    obtain ⟨z,sub⟩ := (mem_active.mp a).2
    obtain ⟨u,hu,ex⟩ := mem_image.mp (sub (mem_image_of_mem (π i) hx))
    obtain ⟨v,hv,ey⟩ := mem_image.mp (sub (mem_image_of_mem (π i) hy))
    have le := ((last_some r t i).mp h).1
    linarith only [dist_triangle x u y,dist_triangle u z y,dist_triangle z v y,
      dist_comm z v,mem_ball.mp hu,mem_ball.mp hv,hD i x u ex.symm,hD i v y ey,
      le,mul_le_mul_of_nonneg_left le hd]

end Rips
