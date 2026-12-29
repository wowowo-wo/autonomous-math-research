import DimensionGrowth.Space

namespace DimensionGrowth

universe u

abbrev Tag (A : ℕ → Type u) (h : ℕ) := Option (Σ k : ℕ, Word (A k) (k+1-2*h))

variable {A : ℕ → Type u}

def tag (h : ℕ) : WordSpace A → Tag A h
  | ⟨k,x⟩ => if k+1 ≤ 2*h then none else some ⟨k,core h x⟩

theorem sameTag (h : ℕ) (a b : WordSpace A) (he : tag h a = tag h b) :
    length a b ≤ 4*h := by
  obtain ⟨k,x⟩ := a
  obtain ⟨j,y⟩ := b
  by_cases e : k = j
  · subst j
    rw [in_block]
    by_cases hk : k+1 ≤ 2*h
    · have := gap_le.mpr (Near.full x y)
      omega
    · have hxy : core h x = core h y := by simpa [tag,hk] using he
      have := core_diam h hxy
      omega
  · rw [across (A := A) x y e]
    have hk : k+1 ≤ 2*h := by
      by_contra hn
      by_cases hj : j+1 ≤ 2*h <;> simp [tag,hn,hj,e] at he
    have hj : j+1 ≤ 2*h := by
      by_contra hn
      simp [tag,hk,hn] at he
    omega

theorem localTags (a : WordSpace A) (h : ℕ) :
    ∃ f : Fin (2*h+1) → Tag A h, ∀ b, length a b ≤ h → tag h b ∈ Set.range f := by
  obtain ⟨k,x⟩ := a
  by_cases hk : k+1 ≤ 2*h
  · refine ⟨fun _ => none,?_⟩
    rintro ⟨j,y⟩ d
    have hj : j+1 ≤ 2*h := by
      by_cases e : k = j
      · omega
      · rw [across (A := A) x y e] at d
        omega
    exact ⟨⟨0,by omega⟩,by simp [tag,hj]⟩
  · refine ⟨fun i => some ⟨k,piece h x i⟩,?_⟩
    rintro ⟨j,y⟩ d
    have e : k = j := by
      by_contra ne
      rw [across (A := A) x y ne] at d
      omega
    subst j
    rw [in_block] at d
    obtain ⟨i,hi⟩ := core_in_ball d
    exact ⟨i,by simp [tag,hk,hi]⟩

theorem partition (A : ℕ → Type u) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (I : Type u) (f : WordSpace A → I),
      (∀ x y, f x = f y → dist x y ≤ 4*r) ∧
      (∀ x, (f '' Metric.closedBall x r).Finite ∧
        (f '' Metric.closedBall x r).ncard ≤ 2*⌊r⌋₊+1) := by
  let h := ⌊r⌋₊
  refine ⟨Tag A h,tag h,?_,?_⟩
  · intro a b e
    change (length a b : ℝ) ≤ _
    have l : (length a b : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast sameTag h a b e
    exact l.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hr) (by norm_num))
  · intro x
    obtain ⟨f,hf⟩ := localTags x h
    have sub : tag h '' Metric.closedBall x r ⊆ Set.range f := by
      rintro _ ⟨y,hy,rfl⟩
      apply hf y
      rw [swap]
      exact Nat.le_floor (show (length y x : ℝ) ≤ r from hy)
    refine ⟨(Set.finite_range f).subset sub,?_⟩
    apply (Set.ncard_le_ncard sub (Set.finite_range f)).trans
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans
      (by simp [Nat.card_eq_fintype_card, h])

/-- A single space has finite balls and linear ball multiplicity at every scale,
yet at scale one no finite coloring has uniformly bounded components. -/
theorem separation :
    (∀ x : Space, ∀ r : ℝ, (Metric.closedBall x r).Finite) ∧
    (∀ r : ℝ, 0 ≤ r → ∃ (I : Type) (f : Space → I),
      (∀ x y, f x = f y → dist x y ≤ 4*r) ∧
      (∀ x, (f '' Metric.closedBall x r).ncard ≤ 2*⌊r⌋₊+1)) ∧
    (∀ (q : ℕ) (D : ℝ) (c : Space → Fin q), ¬ BoundedColoring 1 D c) := by
  refine ⟨finiteBalls,?_,noFiniteColor⟩
  intro r hr
  obtain ⟨I,f,h,k⟩ := partition Alphabet r hr
  exact ⟨I,f,h,fun x => (k x).2⟩

end DimensionGrowth
