import ProductBarycenters.Base

namespace Split

theorem collapse {I Y : Type} {q : I → I → ℝ} {e : Y → Y → ℝ}
    (hq : Space q) (he : Space e) (hi : Injective e) (a : Y → I)
    (ha : ∀ x y, q (a x) (a y) = e x y) (p : I) (b : Y) {r : ℝ}
    (hr : 0 ≤ r) (hs : ∀ y, r + e b y ≤ q p (a y)) :
    ∃ f : I → Y, f p = b ∧ (∀ y, f (a y) = y) ∧
      ∀ i j, e (f i) (f j) + |max 0 (r-q p i) - max 0 (r-q p j)| ≤ q i j := by
  let u (i : I) := max 0 (q p i-r)
  let Q (i j : I) := min (q i j) (u i + u j)
  have nn (i : I) : 0 ≤ u i := le_max_left _ _
  have rad (i : I) : q p i-r ≤ u i := le_max_right _ _
  have lip (i j : I) : u i ≤ q i j + u j := by
    apply max_le
    · exact add_nonneg (hq.nn i j) (nn j)
    linarith [hq.tri p j i,hq.symm j i,rad j]
  have hQ : Space Q := by
    refine ⟨?_,?_,?_⟩
    · intro i
      unfold Q
      rw [hq.self,min_eq_left (add_nonneg (nn i) (nn i))]
    · intro i j
      unfold Q
      rw [hq.symm i j,add_comm]
    · intro i j k
      have a₁ : Q i k ≤ q i k := min_le_left _ _
      have a₂ : Q i k ≤ u i + u k := min_le_right _ _
      have pick (x y : I) : Q x y = q x y ∨ Q x y = u x + u y := min_choice _ _
      rcases pick i j with h|h <;> rcases pick j k with g|g <;>
        linarith [hq.tri i j k,lip i j,lip k j,hq.symm k j,nn j]
  have fixed (y : Y) : e b y ≤ Q p (a y) := by
    apply le_min <;> linarith [hs y,nn p,rad (a y)]
  let R (i : I) (x : Y) := (i = p ∧ x = b) ∨ i = a x
  have agree : ∀ i x j y, R i x → R j y → e x y ≤ Q i j := by
    rintro i x j y (⟨rfl,rfl⟩|rfl) (⟨rfl,rfl⟩|rfl)
    · rw [he.self,hQ.self]
    · exact fixed _
    · rw [he.symm,hQ.symm]
      exact fixed _
    apply le_min
    · exact (ha x y).ge
    linarith [he.tri x b y,he.symm x b,hs x,hs y,rad (a x),rad (a y)]
  obtain ⟨f,hf,ext⟩ := hi Q hQ R agree
  refine ⟨f,ext p b (.inl ⟨rfl,rfl⟩),fun y => ext (a y) y (.inr rfl),?_⟩
  let v (i : I) := max 0 (r-q p i)
  have diff (i j : I) : e (f i) (f j) + (v i - v j) ≤ q i j := by
    have h₁ : e (f i) (f j) ≤ q i j := (hf i j).trans (min_le_left _ _)
    have h₂ : e (f i) (f j) ≤ u i + u j := (hf i j).trans (min_le_right _ _)
    rcases le_total r (q p i) with h|h
    · have z : v i = 0 := max_eq_left (sub_nonpos.mpr h)
      linarith [show 0 ≤ v j from le_max_left _ _]
    have z : u i = 0 := max_eq_left (sub_nonpos.mpr h)
    have w : v i = r-q p i := max_eq_right (sub_nonneg.mpr h)
    rcases max_choice 0 (q p j-r) with k|k
    · change u j = 0 at k
      linarith [hq.tri p i j,show r-q p j ≤ v j from le_max_right _ _]
    change u j = q p j-r at k
    linarith [hq.tri p i j,show 0 ≤ v j from le_max_left _ _]
  intro i j
  change e (f i) (f j) + |v i - v j| ≤ q i j
  rcases le_total (v i) (v j) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [diff j i,he.symm (f i) (f j),hq.symm i j]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact diff i j

end Split
