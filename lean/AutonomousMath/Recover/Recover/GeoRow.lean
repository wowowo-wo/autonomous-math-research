import Recover.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # One-row extensions and tight bounds

An extremal value at a missing pair forces a tight triangle with a measured
leg at either prescribed endpoint. Only the row at that endpoint needs to
vary in the argument.
-/

namespace Recover.Geo

variable {X : Type} {d : Table X} {x y : X} {R : X → X → Prop}

def Respects (R : X → X → Prop) (d e : Table X) : Prop :=
  ∀ u v, R u v → e u v = d u v

def Upper (R : X → X → Prop) (d : Table X) (x y : X) : Prop :=
  ∀ e : Table X, Metric e → Respects R d e → e x y ≤ d x y

def Lower (R : X → X → Prop) (d : Table X) (x y : X) : Prop :=
  ∀ e : Table X, Metric e → Respects R d e → d x y ≤ e x y

private theorem nonneg (md : Metric d) (a b : X) : 0 ≤ d a b := by
  by_cases h : a = b
  · rw [h, md.diag]
  · exact (md.pos h).le

/-- Extend prescribed distances from one vertex by taking the minimum of
the upper bounds supplied by the anchors. -/
private theorem extend (md : Metric d) (T : Finset X) (nt : T.Nonempty)
    (f : X → ℝ) (pos : ∀ a ∈ T, 0 < f a)
    (up : ∀ a ∈ T, ∀ b ∈ T, f a ≤ f b + d b a)
    (low : ∀ a ∈ T, ∀ b ∈ T, d a b ≤ f a + f b) :
    ∃ g : X → ℝ, (∀ a ∈ T, g a = f a) ∧ (∀ a, 0 < g a) ∧
      (∀ a b, g a ≤ g b + d b a) ∧ (∀ a b, d a b ≤ g a + g b) := by
  choose z hz hm using fun a : X => T.exists_min_image (fun t => f t + d t a) nt
  let g (a : X) := f (z a) + d (z a) a
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact le_antisymm (by simpa [md.diag] using hm a a ha) (up a ha _ (hz a))
  · intro a
    exact add_pos_of_pos_of_nonneg (pos _ (hz a)) (nonneg md _ _)
  · intro a b
    apply (hm a (z b) (hz b)).trans
    dsimp [g]
    linarith [md.tri (z b) b a]
  · intro a b
    dsimp [g]
    linarith [md.tri a (z a) b, md.tri (z a) (z b) b, md.symm (z a) a,
      low _ (hz a) _ (hz b)]

private theorem replaceRow (md : Metric d) (x : X) (g : X → ℝ)
    (pos : ∀ a, 0 < g a) (up : ∀ a b, g a ≤ g b + d b a)
    (low : ∀ a b, d a b ≤ g a + g b) :
    ∃ e : Table X, Metric e ∧ (∀ a, a ≠ x → e x a = g a) ∧
      (∀ a b, a ≠ x → b ≠ x → e a b = d a b) := by
  classical
  let e : Table X := fun a b =>
    if a = x then (if b = x then 0 else g b) else (if b = x then g a else d a b)
  have diag (a : X) : e a a = 0 := by
    by_cases h : a = x <;> simp [e, h, md.diag]
  have symm (a b : X) : e a b = e b a := by
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [e, ha, hb, md.symm a b]
  have ep : ∀ {a b : X}, a ≠ b → 0 < e a b := by
    intro a b ne
    by_cases ha : a = x
    · have hb : b ≠ x := by rintro rfl; exact ne ha
      simpa [e, ha, hb] using pos b
    by_cases hb : b = x
    · simpa [e, ha, hb] using pos a
    simpa [e, ha, hb] using md.pos ne
  refine ⟨e, ⟨diag, symm, ep, ?_⟩, fun a ha => by simp [e, ha],
    fun a b ha hb => by simp [e, ha, hb]⟩
  intro a b c
  by_cases ab : a = b
  · rw [ab, diag, zero_add]
  by_cases bc : b = c
  · rw [bc, diag, add_zero]
  by_cases ax : a = x
  · have bx : b ≠ x := fun h => ab (ax.trans h.symm)
    by_cases cx : c = x
    · have h := (pos b).le
      simpa [e, ax, bx, cx] using add_nonneg h h
    simpa [e, ax, bx, cx] using up c b
  by_cases bx : b = x
  · have cx : c ≠ x := fun h => bc (bx.trans h.symm)
    simpa [e, ax, bx, cx] using low a c
  by_cases cx : c = x
  · simpa [e, ax, bx, cx, md.symm b a, add_comm] using up a b
  simpa [e, ax, bx, cx] using md.tri a b c

variable [Fintype X]

private theorem vary (md : Metric d) (rs : ∀ a b, R a b → R b a)
    (xy : x ≠ y) (miss : ¬ R x y) (r : ℝ) (rp : 0 < r)
    (valid : ∀ w, R x w → w ≠ x →
      r ≤ d x w + d w y ∧ d x w ≤ r + d w y ∧ d w y ≤ d x w + r) :
    ∃ e, Metric e ∧ Respects R d e ∧ e x y = r := by
  classical
  let T := insert y (Finset.univ.filter fun w => R x w ∧ w ≠ x)
  let f (a : X) := if a = y then r else d x a
  have old (a : X) (ha : a ∈ T) (ay : a ≠ y) : R x a ∧ a ≠ x := by
    simpa [T, ay] using ha
  have fp (a : X) (ha : a ∈ T) : 0 < f a := by
    by_cases ay : a = y
    · simpa [f, ay] using rp
    simpa [f, ay] using md.pos (old a ha ay).2.symm
  have pair (a : X) (ha : a ∈ T) (b : X) (hb : b ∈ T) :
      f a ≤ f b + d b a ∧ d a b ≤ f a + f b := by
    by_cases ay : a = y
    · subst a
      by_cases by' : b = y
      · subst b
        simp only [md.diag, add_zero, le_refl, true_and]
        exact add_nonneg (fp y ha).le (fp y ha).le
      obtain ⟨v₁, _, v₃⟩ := valid b (old b hb by').1 (old b hb by').2
      simp only [f, by', ↓reduceIte]
      exact ⟨v₁, by rw [md.symm y b, add_comm]; exact v₃⟩
    by_cases by' : b = y
    · subst b
      obtain ⟨_, v₂, v₃⟩ := valid a (old a ha ay).1 (old a ha ay).2
      simp only [f, ay, ↓reduceIte]
      exact ⟨by rw [md.symm y a]; exact v₂, v₃⟩
    simp only [f, ay, by', ↓reduceIte]
    exact ⟨md.tri x b a, by rw [md.symm x a]; exact md.tri a x b⟩
  have yt : y ∈ T := Finset.mem_insert_self _ _
  obtain ⟨g, keep, pos, up, low⟩ := extend md T ⟨y, yt⟩ f fp
    (fun a ha b hb => (pair a ha b hb).1) (fun a ha b hb => (pair a ha b hb).2)
  obtain ⟨e, me, row, off⟩ := replaceRow md x g pos up low
  have kept (w : X) (hw : R x w) : e x w = d x w := by
    by_cases wx : w = x
    · rw [wx, me.diag, md.diag]
    have wy : w ≠ y := fun he => miss (he ▸ hw)
    have wt : w ∈ T := by simp [T, hw, wx]
    rw [row w wx, keep w wt]
    simp [f, wy]
  refine ⟨e, me, ?_, ?_⟩
  · intro a b hab
    by_cases ax : a = x
    · subst a
      exact kept b hab
    by_cases bx : b = x
    · subst b
      rw [me.symm, md.symm]
      exact kept a (rs a x hab)
    exact off a b ax bx
  · rw [row y xy.symm, keep y yt]
    simp [f]

private theorem slack (P : X → Prop) (gap : X → ℝ)
    (pos : ∀ w, P w → 0 < gap w) : ∃ δ : ℝ, 0 < δ ∧ ∀ w, P w → δ ≤ gap w := by
  classical
  let T := Finset.univ.filter P
  by_cases nt : T.Nonempty
  · obtain ⟨w, hw, best⟩ := T.exists_min_image gap nt
    exact ⟨gap w, pos w (Finset.mem_filter.mp hw).2,
      fun z hz => best _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩
  exact ⟨1, one_pos, fun w hw => (nt ⟨w, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hw⟩⟩).elim⟩

theorem upper_neighbor (md : Metric d) (rs : ∀ a b, R a b → R b a)
    (xy : x ≠ y) (h : Upper R d x y) :
    ∃ w, R x w ∧ w ≠ x ∧ d x y = d x w + d w y := by
  by_cases edge : R x y
  · exact ⟨y, edge, xy.symm, by rw [md.diag, add_zero]⟩
  by_contra bad
  obtain ⟨δ, dp, gap⟩ := slack (fun w => R x w ∧ w ≠ x)
    (fun w => d x w + d w y - d x y) (by
      intro w hw
      have ne : d x y ≠ d x w + d w y := fun e => bad ⟨w, hw.1, hw.2, e⟩
      exact sub_pos.mpr ((md.tri x w y).lt_of_ne ne))
  obtain ⟨e, me, he, eq⟩ := vary md rs xy edge (d x y + δ) (add_pos (md.pos xy) dp)
    (by
      intro w hw wx
      have t := gap w ⟨hw, wx⟩
      have q := md.tri x y w
      rw [md.symm y w] at q
      have q' := md.tri w x y
      rw [md.symm w x] at q'
      exact ⟨by linarith, by linarith, by linarith⟩)
  linarith [h e me he]

theorem lower_neighbor (md : Metric d) (rs : ∀ a b, R a b → R b a)
    (xy : x ≠ y) (h : Lower R d x y) :
    ∃ w, R x w ∧ w ≠ x ∧ (d x w = d x y + d w y ∨ d w y = d x w + d x y) := by
  by_cases edge : R x y
  · exact ⟨y, edge, xy.symm, Or.inl (by rw [md.diag, add_zero])⟩
  by_contra bad
  obtain ⟨δ, dp, gap⟩ := slack (fun w => R x w ∧ w ≠ x)
    (fun w => min (d x y + d w y - d x w) (d x w + d x y - d w y)) (by
      intro w hw
      have ne : d x w ≠ d x y + d w y := fun e => bad ⟨w, hw.1, hw.2, Or.inl e⟩
      have ne' : d w y ≠ d x w + d x y := fun e => bad ⟨w, hw.1, hw.2, Or.inr e⟩
      have q := md.tri x y w
      rw [md.symm y w] at q
      have q' := md.tri w x y
      rw [md.symm w x] at q'
      exact lt_min (sub_pos.mpr (q.lt_of_ne ne)) (sub_pos.mpr (q'.lt_of_ne ne')))
  let t := min δ (d x y / 2)
  have tp : 0 < t := lt_min dp (half_pos (md.pos xy))
  have rp : 0 < d x y - t := by
    have ht : t ≤ d x y / 2 := min_le_right _ _
    linarith
  obtain ⟨e, me, he, eq⟩ := vary md rs xy edge (d x y - t) rp (by
    intro w hw wx
    have le : t ≤ δ := min_le_left _ _
    obtain ⟨v, v'⟩ := le_min_iff.mp (gap w ⟨hw, wx⟩)
    exact ⟨by linarith [md.tri x w y], by linarith, by linarith⟩)
  linarith [h e me he]

end Recover.Geo
