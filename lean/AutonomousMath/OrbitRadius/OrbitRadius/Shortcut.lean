import OrbitRadius.Base

namespace OrbitRadius

variable {X B Q : Type}

def sumMat (r : Mat B) (d : Mat Q) : Mat (B × Q) where
  d x y := r.d x.1 y.1 + d.d x.2 y.2
  refl x := by rw [r.refl, d.refl, add_zero]
  symm x y := by rw [r.symm, d.symm]
  pos := by
    intro x y h
    by_cases e : x.1 = y.1
    · exact add_pos_of_nonneg_of_pos (r.nn _ _) (d.pos fun h' => h (Prod.ext e h'))
    · exact add_pos_of_pos_of_nonneg (r.pos e) (d.nn _ _)
  tri x y z := by linarith [r.tri x.1 y.1 z.1, d.tri x.2 y.2 z.2]

private def cut (d : Mat X) (a b : X) (s : ℝ) (x y : X) :=
  min (d.d x y) (min (d.d x a + s + d.d b y) (d.d x b + s + d.d a y))

private theorem cut_tri (d : Mat X) (a b : X) (s : ℝ) (hs : 0 < s) (x y z : X) :
    cut d a b s x z ≤ cut d a b s x y + cut d a b s y z := by
  have h₀ : cut d a b s x z ≤ d.d x z := min_le_left _ _
  have h₁ : cut d a b s x z ≤ d.d x a + s + d.d b z :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : cut d a b s x z ≤ d.d x b + s + d.d a z :=
    (min_le_right _ _).trans (min_le_right _ _)
  unfold cut at *
  rw [← min_add_add_right, ← min_add_add_right]
  simp only [← min_add_add_left, le_min_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linarith [d.tri x y z]
  · linarith [d.tri x y a]
  · linarith [d.tri x y b]
  · linarith [d.tri b y z]
  · linarith [d.nn b y, d.nn y a]
  · linarith [d.tri x a z, d.nn b y, d.nn y b]
  · linarith [d.tri a y z]
  · linarith [d.tri x b z, d.nn a y, d.nn y a]
  · linarith [d.nn a y, d.nn y b]

def shortcut (d : Mat X) (a b : X) (s : ℝ) (hs : 0 < s) : Mat X where
  d := cut d a b s
  refl x := by
    unfold cut
    rw [d.refl, min_eq_left]
    exact le_min (by linarith [d.nn x a, d.nn b x]) (by linarith [d.nn x b, d.nn a x])
  symm x y := by
    unfold cut
    rw [d.symm x y, d.symm x a, d.symm x b, d.symm b y, d.symm a y,
      min_comm (_ + s + d.d y b)]
    congr 2 <;> linarith
  pos := by
    intro x y h
    exact lt_min (d.pos h) (lt_min (by linarith [d.nn x a, d.nn b y])
      (by linarith [d.nn x b, d.nn a y]))
  tri := cut_tri d a b s hs

theorem shortcut_floor (r : Mat B) (d : Mat Q) (u v : B) (x y : Q) (s : ℝ)
    (hs : 0 < s) (hl : d.d x y ≤ s + r.d u v) :
    ∃ f : Mat (B × Q), Internal d f ∧
      (∀ i j a b, f.d (i,a) (j,b) ≤ r.d i j + d.d a b) ∧ f.d (u,x) (v,y) ≤ s := by
  refine ⟨shortcut (sumMat r d) (u,x) (v,y) s hs, ?_, fun _ _ _ _ => min_le_left _ _, ?_⟩
  · intro i a b
    simp only [shortcut, cut, sumMat, r.refl, zero_add]
    apply min_eq_left
    apply le_min
    · linarith [r.tri u i v, r.symm u i, r.symm v i, d.tri a x b, d.tri x y b]
    · linarith [r.tri u i v, d.tri a y b, d.tri y x b, d.symm y x]
  · simp only [shortcut, cut, sumMat, r.refl, d.refl, zero_add, add_zero]
    exact (min_le_right _ _).trans (min_le_left _ _)

end OrbitRadius
