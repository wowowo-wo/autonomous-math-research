import Rips.NetCharge

namespace Rips
open Classical Finset

theorem nets {X : Type} [Fintype X] [MetricSpace X] {m : ℕ} (r : Fin m → ℝ)
    (pos : ∀ i, 0 < r i) (grow : ∀ i j, i < j → 2 * r i ≤ r j)
    (first : ∀ x y : X, x ≠ y → ∃ j, dist y x ≤ r j ∧
      (∀ i, dist y x ≤ r i → j ≤ i) ∧ r j ≤ 2 * dist y x) :
    ∃ L : Finset (X × Fin m), L.card ≤ 10 * Fintype.card X ∧
      ∀ i : Fin m, ∀ x : X, ∀ A : Finset X, 2 ≤ A.card →
        (∀ y ∈ A, dist y x ≤ r i) →
        ∃ p ∈ L, p.2 ≤ i ∧ ∀ y ∈ A, dist y p.1 ≤ 2 * r p.2 := by
  obtain ⟨D⟩ := net_exists (X := X) r pos grow
  refine ⟨D.charges,D.charges_bound,?_⟩
  intro i x A ha ball
  obtain ⟨y,hy,hmax⟩ := A.exists_max_image (fun y => dist y x) (card_pos.mp (by omega))
  have ne : x ≠ y := by
    intro e
    subst y
    have sub : A ⊆ {x} := by
      intro z hz
      have h : dist z x ≤ dist x x := hmax z hz
      rw [dist_self] at h
      exact mem_singleton.mpr (dist_eq_zero.mp (le_antisymm h dist_nonneg))
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  obtain ⟨j,yr,ji,ry⟩ := first x y ne
  obtain ⟨z,hz,xz⟩ := D.cover j x
  obtain ⟨w,hw,yw⟩ := D.cover j y
  have zw : z ≠ w := by
    intro e
    subst w
    linarith only [xz,yw,ry,dist_triangle y z x,dist_comm x z,pos j]
  have near : 8 * dist z w ≤ 10 * r j := by
    linarith only [xz,yw,yr,dist_triangle z x w,dist_triangle x y w,
      dist_comm x z,dist_comm x y]
  refine ⟨(z,j),D.listed pos grow j z w hz hw zw near,ji i (ball y hy),?_⟩
  intro a haa
  change dist a z ≤ 2 * r j
  have h : dist a x ≤ dist y x := hmax a haa
  linarith only [dist_triangle a x z,h,yr,xz,pos j]

end Rips
