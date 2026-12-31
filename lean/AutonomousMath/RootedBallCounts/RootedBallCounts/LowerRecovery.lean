import RootedBallCounts.LowerMetric

/-! Recovering the orientation from the extra zeros at the right end. -/

namespace RootedBallCounts.Caterpillar

variable {m p R L : ℕ} {w v : Fin L → Prop}

theorem mark_bounds (words : Fin m → Fin p → Bool) (a : Layout m R)
    {z : ℤ} (h : marked words a z) :
    4*(R : ℤ) ≤ z ∧ z + 4*(R : ℤ) < ↑(m * width R p) := by
  obtain ⟨i,hi⟩ := h
  have hB : i.val * width R p + width R p ≤ m * width R p := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (width R p) i.isLt
  have ht : 0 ≤ z - (↑(i.val * width R p) + 4*(R : ℤ) + (a.2 i).val) ∧
      z - (↑(i.val * width R p) + 4*(R : ℤ) + (a.2 i).val) ≤ (p : ℤ) + 1 := by
    by_contra hn
    rw [outside _ (by omega)] at hi
    contradiction
  unfold width at *
  omega

/-- Asymmetry comes from the unused positions in the spine budget. -/
structure Padded (R : ℕ) (w : Fin L → Prop) : Prop where
  positive : 1 ≤ R
  left : ∃ i, w i ∧ i.val ≤ 5*R
  margin : ∀ i, w i → 4*R ≤ i.val ∧ i.val + 8*R < L

theorem padded (hm : 1 ≤ m) (hr : 1 ≤ R) (hl : m * width R p + 4*R ≤ L)
    (words : Fin m → Fin p → Bool) (a : Layout m R) :
    Padded R (spine L words a) := by
  have hw : width R p ≤ m * width R p := by
    simpa using Nat.mul_le_mul_right (width R p) hm
  have hb : 9*R+p+2 ≤ m * width R p := hw
  refine ⟨hr, ?_, ?_⟩
  · let i : Fin m := ⟨0,hm⟩
    refine ⟨⟨4*R + (a.2 i).val, by omega⟩, ⟨i,?_⟩, ?_⟩
    · change segment _ ((↑(4*R + (a.2 i).val) : ℤ) - (↑(0 * width R p) +
        4*(R : ℤ) + (a.2 i).val)) = true
      rw [Nat.zero_mul, show (↑(4*R + (a.2 i).val) : ℤ) -
        (↑(0 : ℕ) + 4*(R : ℤ) + (a.2 i).val) = 0 by omega]
      simp [segment]
    · simp only
      omega
  · intro i hi
    have := mark_bounds words a hi
    omega

variable (w) in
def leftEnd (hL : 0 < L) := base w ⟨0,hL⟩

variable (w) in
def rightEnd (hL : 0 < L) := base w ⟨L-1, by omega⟩

theorem d_base (i : Fin L) (x : Vertex w) :
    d (base w i) x = i.val - (pos x).val + ((pos x).val - i.val) + ht x := by
  unfold d
  split
  · rename_i hx
    subst x
    simp
  · simp

theorem d_left (hL : 0 < L) (x : Vertex w) :
    d (leftEnd w hL) x = (pos x).val + ht x := by
  simp [leftEnd, d_base]

theorem d_right (hL : 0 < L) (x : Vertex w) :
    d (rightEnd w hL) x = L-1 - (pos x).val + ht x := by
  unfold rightEnd
  rw [d_base]
  simp only
  omega

theorem d_ends (hL : 0 < L) :
    d (leftEnd w hL) (rightEnd w hL) = L-1 := by
  rw [d_left]
  exact Nat.add_zero _

theorem Padded.long (h : Padded R w) : 2 ≤ L := by
  obtain ⟨i,hi,_⟩ := h.left
  have := h.margin i hi
  have := h.positive
  omega

theorem Padded.inner (h : Padded R w) (x : Vertex w) :
    ht x = 0 ∨ (ht x = 1 ∧ 4*R ≤ (pos x).val ∧ (pos x).val + 8*R < L) := by
  by_cases e : ht x = 0
  · exact Or.inl e
  · have hh : ht x = 1 := by have := ht_le x; omega
    exact Or.inr ⟨hh,h.margin _ (x.property hh)⟩

theorem Padded.ends (h : Padded R w) (hL : 0 < L) {x y : Vertex w} (e : d x y = L-1) :
    (x = leftEnd w hL ∧ y = rightEnd w hL) ∨
    (x = rightEnd w hL ∧ y = leftEnd w hL) := by
  have hx := h.inner x
  have hy := h.inner y
  have hr := h.positive
  have hp := h.long
  unfold d at e
  split at e
  · omega
  · have q : ht x = 0 ∧ ht y = 0 ∧
        (((pos x).val = 0 ∧ (pos y).val = L-1) ∨
         ((pos x).val = L-1 ∧ (pos y).val = 0)) := by omega
    rcases q with ⟨q₁,q₂,⟨q₃,q₄⟩|⟨q₃,q₄⟩⟩
    · exact Or.inl ⟨ext_vertex (Fin.ext q₃) q₁, ext_vertex (Fin.ext q₄) q₂⟩
    · exact Or.inr ⟨ext_vertex (Fin.ext q₃) q₁, ext_vertex (Fin.ext q₄) q₂⟩


def Isometric (w v : Fin L → Prop) : Prop :=
  ∃ e : Vertex w ≃ Vertex v, ∀ x y, d (e x) (e y) = d x y

theorem Isometric.symm (h : Isometric w v) : Isometric v w := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm, fun x y => by simpa using (he (e.symm x) (e.symm y)).symm⟩

theorem Padded.mark_mono (hw : Padded R w) (hv : Padded R v) (h : Isometric w v) :
    ∀ i, w i → v i := by
  have hL : 0 < L := by have := hw.long; omega
  obtain ⟨e,he⟩ := h
  have hends := hv.ends hL ((he _ _).trans (d_ends (w := w) hL))
  rcases hends with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · intro i hi
    let x : Vertex w := ⟨(i,1),fun _ => hi⟩
    have hp : pos x = i := rfl
    have hh : ht x = 1 := rfl
    have h₁ := he (leftEnd w hL) x
    have h₂ := he (rightEnd w hL) x
    rw [hl,d_left,d_left] at h₁
    rw [hr,d_right,d_right] at h₂
    have heq : pos (e x) = i := Fin.ext (by omega)
    rw [← heq]
    exact (e x).property (show ht (e x) = 1 by omega)
  · obtain ⟨i,hi,hi'⟩ := hw.left
    let x : Vertex w := ⟨(i,1),fun _ => hi⟩
    have hp : pos x = i := rfl
    have hh : ht x = 1 := rfl
    have h₁ := he (leftEnd w hL) x
    have h₂ := he (rightEnd w hL) x
    rw [hl,d_right,d_left] at h₁
    rw [hr,d_left,d_right] at h₂
    have := hv.inner (e x)
    have := hv.positive
    omega

theorem Padded.recovery (hw : Padded R w) (hv : Padded R v) (h : Isometric w v) : w = v :=
  funext fun i => propext ⟨hw.mark_mono hv h i, hv.mark_mono hw h.symm i⟩

/-- The extra padding makes the spine orientation intrinsic. There is no factor
of two lost to reversal under this length hypothesis. -/
theorem layouts_distinct (hm : 1 ≤ m) (hr : 1 ≤ R) (hl : m * width R p + 4*R ≤ L)
    {words : Fin m → Fin p → Bool} (hw : Function.Injective words)
    {a b : Layout m R} (h : Isometric (spine L words a) (spine L words b)) : a = b :=
  spine_injective (by omega : m * width R p ≤ L) hw
    ((padded hm hr hl words a).recovery (padded hm hr hl words b) h)

end RootedBallCounts.Caterpillar
