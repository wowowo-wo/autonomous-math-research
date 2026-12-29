import IntervalLink.CutGrid

/-! # Choosing bridges between two lists at a single scale -/

namespace IntervalLink.Cut

open Finset

variable {V : Type*} [LinearOrder V] {A B S : Finset V}
  {d : V → V → ℝ} {r t z : ℝ}

/-- Scan from the right. A representative covers only points to its left. -/
private theorem representatives (hd : Metric d) (hr : 0 < r) (A : Finset V) :
    ∃ R ⊆ A, Separated d r R ∧ ∀ x ∈ A, ∃ a ∈ R, x ≤ a ∧ d x a ≤ r := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · let a := A.max' ha
      have ham : a ∈ A := max'_mem A ha
      let T := A.filter (fun x => r < d x a)
      have hsub : T ⊂ A := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        have h' := (mem_filter.mp (h ham)).2
        rw [hd.refl] at h'
        exact hr.le.not_gt h'
      obtain ⟨R, hR, hsep, hcov⟩ := ih T hsub
      refine ⟨insert a R, insert_subset ham (hR.trans hsub.1), ?_, ?_⟩
      · intro i hi j hj hne
        rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
        · exact (hne rfl).elim
        · rw [hd.symm]
          exact (mem_filter.mp (hR hj')).2
        · exact (mem_filter.mp (hR hi')).2
        · exact hsep _ hi' _ hj' hne
      · intro x hx
        rcases le_or_gt (d x a) r with h | h
        · exact ⟨a, mem_insert_self _ _, le_max' A x hx, h⟩
        · obtain ⟨b, hb, hxb⟩ := hcov x (mem_filter.mpr ⟨hx, h⟩)
          exact ⟨b, mem_insert_of_mem hb, hxb⟩
    · rw [not_nonempty_iff_eq_empty.mp ha]
      exact ⟨∅, Subset.rfl, by simp [Separated]⟩

/-- For each representative `a`, use the first point on the other side at
distance at most `(1+z)t`. Shorter connections are served at previous scales. -/
theorem bridges (hd : Metric d) (hA : A ⊆ S) (hB : B ⊆ S)
    (ht : 0 < t) (hz : 0 < z) (hz' : z ≤ 1) (hr : z * t ≤ r) :
    ∃ F : Finset (V × V), F.card ≤ 2 * budget d S z t ∧
      ∀ x ∈ A, ∀ y ∈ B, d x y ≤ t → ∃ a ∈ A, ∃ b ∈ B,
        x ≤ a ∧ b ≤ y ∧ d x a ≤ z * t ∧ d a b ≤ (1 + z) * t ∧
        (d a b ≤ r ∨ (a, b) ∈ F) := by
  obtain ⟨R, hR, hsep, hcov⟩ := representatives hd (mul_pos hz ht) A
  have find (a : V) : ∃ b, ∀ y ∈ B, d a y ≤ (1 + z) * t →
      b ∈ B ∧ b ≤ y ∧ d a b ≤ (1 + z) * t := by
    let T := B.filter (fun y => d a y ≤ (1 + z) * t)
    by_cases h : T.Nonempty
    · obtain ⟨hm, hd'⟩ := mem_filter.mp (min'_mem T h)
      exact ⟨T.min' h, fun y hy hle => ⟨hm, min'_le T _ (mem_filter.mpr ⟨hy, hle⟩), hd'⟩⟩
    · exact ⟨a, fun y hy hle => (h ⟨y, mem_filter.mpr ⟨hy, hle⟩⟩).elim⟩
  choose f hf using find
  let P := R.filter (fun a => f a ∈ B ∧ r < d a (f a) ∧ d a (f a) ≤ (1 + z) * t)
  have hP : P ⊆ R := filter_subset _ _
  refine ⟨P.image (fun a => (a, f a)), card_image_le.trans ?_, ?_⟩
  · refine charge hd ht hz hz' (hP.trans (hR.trans hA))
      (fun x hx y hy => hsep x (hP hx) y (hP hy)) ?_
    intro a ha
    obtain ⟨hb, hlow, hhigh⟩ := (mem_filter.mp ha).2
    exact ⟨f a, hB hb, hr.trans_lt hlow, by linarith [mul_le_mul_of_nonneg_right hz' ht.le]⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, hxa, hdist⟩ := hcov x hx
    obtain ⟨hb, hby, hab⟩ := hf a y hy (by linarith [hd.tri a x y, hd.symm x a])
    refine ⟨a, hR ha, f a, hb, hxa, hby, hdist, hab, ?_⟩
    rcases le_or_gt (d a (f a)) r with h | h
    · exact .inl h
    · exact .inr (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hb, h, hab⟩, rfl⟩)

end IntervalLink.Cut
