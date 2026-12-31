import ProductBarycenters.Base

namespace Split

variable {X : Type} {d : X → X → ℝ}

/-- Extend the identity at time zero and a prescribed arrival at time d x y. -/
theorem motion (hd : Space d) (hi : Injective d) (x y : X) :
    ∃ f : X → ℝ → X, (∀ z, f z 0 = z) ∧ f x (d x y) = y ∧
      ∀ z w t s, d (f z t) (f w s) ≤ d z w + |t-s| := by
  have hreal : Space (fun t s : ℝ => |t-s|) :=
    ⟨fun t => by simp, abs_sub_comm, abs_sub_le⟩
  let q := addDist d (fun t s : ℝ => |t-s|)
  have hq : Space q := hd.add hreal
  let R := fun u z => u = (z, (0 : ℝ)) ∨ (u = (x,d x y) ∧ z = y)
  have bridge (z : X) : d z y ≤ q (z,0) (x,d x y) := by
    simpa [q, addDist, abs_of_nonneg (hd.nn x y)] using hd.tri z x y
  have hs : ∀ u z v w, R u z → R v w → d z w ≤ q u v := by
    rintro u z v w (rfl | ⟨rfl, rfl⟩) (rfl | ⟨rfl, rfl⟩)
    · simp [q, addDist]
    · exact bridge z
    · rw [hd.symm, hq.symm]
      exact bridge w
    · rw [hd.self, hq.self]
  obtain ⟨g, hg, he⟩ := hi q hq R hs
  exact ⟨fun z t => g (z,t), fun z => he _ _ (.inl rfl),
    he _ _ (.inr ⟨rfl,rfl⟩), fun z w t s => hg (z,t) (w,s)⟩

theorem smaller (hd : Space d) (hi : Injective d) (sep : Separated d)
    (x y : X) (hxy : x ≠ y) {r : ℝ} (hr : 0 < r) :
    ∃ z, x ≠ z ∧ d x z ≤ r := by
  obtain ⟨f, h0, hy, hf⟩ := motion hd hi x y
  have hp : 0 < d x y := lt_of_le_of_ne (hd.nn x y) (fun h => hxy (sep _ _ h.symm))
  let t := min r (d x y)
  have ht : 0 < t := lt_min hr hp
  have hle : t ≤ d x y := min_le_right _ _
  refine ⟨f x t, ?_, ?_⟩
  · intro h
    have hb := hf x x t (d x y)
    rw [← h, hy, hd.self, abs_of_nonpos (sub_nonpos.mpr hle)] at hb
    linarith
  · have hb := hf x x 0 t
    rw [h0, hd.self, zero_add, zero_sub, abs_neg, abs_of_pos ht] at hb
    exact hb.trans (min_le_left _ _)

end Split
