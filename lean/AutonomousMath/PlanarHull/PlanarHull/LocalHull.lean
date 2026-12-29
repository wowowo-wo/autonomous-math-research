import PlanarHull.Hull

/-! # Uniform finite covers of extremal-function spaces -/

namespace PlanarHull
noncomputable section

variable {A : Type*} {r : A → A → ℝ} {s ε : ℝ} {K L : ℕ}

def LocalHull (r : A → A → ℝ) := {f : A → ℝ // Extremal r f}

def localDist (f g : LocalHull r) : ℝ := sSup (Set.range fun x => |f.val x - g.val x|)

def localVertex (m : Metric r) (p : A) : LocalHull r := by
  refine ⟨r p,?_,?_⟩
  · intro x y
    rw [m.sym p x]
    exact m.tri ..
  · intro x ε he
    exact ⟨p,by rw [m.diag,m.sym x p]; linarith⟩

theorem local_nonempty [Nonempty A] (m : Metric r) : Nonempty (LocalHull r) :=
  ⟨localVertex m (Classical.arbitrary A)⟩

namespace LocalHull

theorem nn (m : Metric r) (f : LocalHull r) (x : A) : 0 ≤ f.val x := by
  have h := f.property.1 x x
  rw [m.diag] at h
  linarith

private theorem side (m : Metric r) (f : LocalHull r) (x y : A) :
    f.val x - f.val y ≤ r x y := by
  apply le_of_forall_pos_le_add
  intro δ pos
  obtain ⟨z,hz⟩ := f.property.2 x δ pos
  linarith [m.tri x y z, f.property.1 y z]

theorem lip (m : Metric r) (f : LocalHull r) (x y : A) :
    |f.val x - f.val y| ≤ r x y :=
  abs_sub_le_iff.mpr ⟨f.side m x y,(f.side m y x).trans_eq (m.sym y x)⟩

theorem upper (m : Metric r) (diam : ∀ x y, r x y ≤ 2*s)
    (f : LocalHull r) (x : A) : f.val x ≤ 2*s := by
  apply le_of_forall_pos_le_add
  intro δ pos
  obtain ⟨y,hy⟩ := f.property.2 x δ pos
  linarith [diam x y,f.nn m y]

end LocalHull

/-- The suprema are finite even without a diameter bound. -/
theorem local_eval (m : Metric r) (f g : LocalHull r) (x : A) :
    |f.val x - g.val x| ≤ localDist f g := by
  have bounded : BddAbove (Set.range fun z => |f.val z - g.val z|) := by
    refine ⟨f.val x + g.val x,?_⟩
    rintro _ ⟨y,rfl⟩
    rw [abs_le]
    constructor <;> linarith [f.side m y x,g.side m y x,f.property.1 y x,g.property.1 y x]
  exact le_csSup bounded (Set.mem_range_self _)

theorem localDist_le [Nonempty A] (f g : LocalHull r) {C : ℝ}
    (h : ∀ x, |f.val x - g.val x| ≤ C) : localDist f g ≤ C := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p,rfl⟩
  exact h p

theorem local_diameter [Nonempty A] (m : Metric r) (diam : ∀ x y, r x y ≤ 2*s)
    (f g : LocalHull r) : localDist f g ≤ 2*s := by
  apply localDist_le
  intro x
  rw [abs_le]
  constructor <;> linarith [f.nn m x,g.nn m x,f.upper m diam x,g.upper m diam x]

theorem localMetric [Nonempty A] (m : Metric r) : Metric (@localDist A r) := by
  constructor
  · intro f
    apply le_antisymm (localDist_le _ _ (by simp))
    exact (abs_nonneg _).trans (local_eval m f f (Classical.arbitrary A))
  · intro f g
    apply le_antisymm
    · exact localDist_le f g fun p => (abs_sub_comm ..).trans_le (local_eval m g f p)
    · exact localDist_le g f fun p => (abs_sub_comm ..).trans_le (local_eval m f g p)
  · intro f g h
    exact localDist_le f h fun p =>
      (abs_sub_le ..).trans (add_le_add (local_eval m f g p) (local_eval m g h p))

/-- Quantize one value per occupied cell. The other two contributions
to the error come from moving each function to the chosen representative. -/
theorem local_entropy [Nonempty A] (m : Metric r) (hs : 0 < s)
    (diam : ∀ x y, r x y ≤ 2*s)
    (color : A → Fin K) (small : ∀ x y, color x = color y → r x y ≤ ε*s)
    (c : ℝ → Fin L)
    (fine : ∀ x y, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 2 → c x = c y → |x-y| ≤ ε) :
    ∃ paint : LocalHull r → (Fin K → Fin (L+1)),
      ∀ f g, paint f = paint g → localDist f g ≤ 3*ε*s := by
  classical
  let paint (f : LocalHull r) (i : Fin K) : Fin (L+1) :=
    if h : ∃ x, color x = i then (c (f.val h.choose / s)).succ else 0
  refine ⟨paint,?_⟩
  intro f g heq
  apply localDist_le
  intro x
  have occ : ∃ y, color y = color x := ⟨x,rfl⟩
  let y := occ.choose
  have e : c (f.val y / s) = c (g.val y / s) := by
    have h := congrFun heq (color x)
    simpa only [paint,dite_eq_left occ,Fin.succ_inj] using h
  have bound (k : LocalHull r) : k.val y / s ≤ 2 := (div_le_iff₀ hs).mpr (k.upper m diam y)
  have mid := fine _ _ (div_nonneg (f.nn m y) hs.le) (bound f)
    (div_nonneg (g.nn m y) hs.le) (bound g) e
  rw [← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs] at mid
  have near (k : LocalHull r) : |k.val y - k.val x| ≤ ε*s :=
    (k.lip m y x).trans (small y x occ.choose_spec)
  have a := near f
  have b := near g
  rw [abs_le] at a b mid ⊢
  constructor <;> linarith

end
end PlanarHull
