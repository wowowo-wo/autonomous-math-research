import CompletionSets.Transfer

/-! # Convex combinations of sharp envelopes

The interpolated family consists of all strict metrics between the two
interpolated tables. Blending individual metrics suffices to prove that
the entries of these tables are the exact bounds of the family.
-/

namespace CompletionSets
noncomputable section

variable {X : Type*} {L U L' U' d e : Table X} {a b t r : ℝ}

def blend (t : ℝ) (d e : Table X) : Table X :=
  fun x y => (1-t)*d x y + t*e x y

@[simp] theorem blend_zero (d e : Table X) : blend 0 d e = d := by
  funext x y
  simp [blend]

@[simp] theorem blend_one (d e : Table X) : blend 1 d e = e := by
  funext x y
  simp [blend]

theorem Strict.blend_strict (m : Strict d) (n : Strict e) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Strict (blend t d e) := by
  have nonneg := sub_nonneg.mpr hi
  refine ⟨⟨fun i j => add_nonneg (mul_nonneg nonneg (m.nn i j)) (mul_nonneg lo (n.nn i j)),
    fun i => ?_,fun i j => ?_,fun i j k => ?_⟩,?_⟩
  · simp [blend,m.diag,n.diag]
  · simp only [blend,m.symm i j,n.symm i j]
  · unfold blend
    linarith only [mul_le_mul_of_nonneg_left (m.tri i j k) nonneg,
      mul_le_mul_of_nonneg_left (n.tri i j k) lo]
  intro i j ne
  rcases lo.eq_or_lt with z|pos
  · rw [← z,blend_zero]
    exact m.pos ne
  exact add_pos_of_nonneg_of_pos (mul_nonneg nonneg (m.nn i j)) (mul_pos pos (n.pos ne))

theorem Fits.blend_fits (m : Fits L U d) (n : Fits L' U' e) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Fits (blend t L L') (blend t U U') (blend t d e) := by
  have nonneg := sub_nonneg.mpr hi
  refine ⟨m.1.blend_strict n.1 lo hi,fun i j => ?_⟩
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left (m.2 i j).1 nonneg)
    (mul_le_mul_of_nonneg_left (n.2 i j).1 lo),
    add_le_add (mul_le_mul_of_nonneg_left (m.2 i j).2 nonneg)
      (mul_le_mul_of_nonneg_left (n.2 i j).2 lo)⟩

private theorem lower_affine (A : Sharp L U) (x y : X) {k s : ℝ} (pos : 0 ≤ k)
    (lower : ∀ d, Fits L U d → r ≤ k*d x y + s) : r ≤ k*L x y + s := by
  rcases pos.eq_or_lt with z|p
  · simpa [← z] using lower U A.top
  apply sub_le_iff_le_add.mp
  rw [mul_comm]
  apply (div_le_iff₀ p).mp
  exact A.low _ _ _ fun d h => (div_le_iff₀ p).mpr (by
    rw [mul_comm]
    exact sub_le_iff_le_add.mpr (lower d h))

theorem Sharp.blend_sharp (A : Sharp L U) (B : Sharp L' U') (lo : 0 ≤ t) (hi : t ≤ 1) :
    Sharp (blend t L L') (blend t U U') := by
  refine ⟨A.top.blend_fits B.top lo hi,fun x y u low => ?_⟩
  unfold blend
  apply lower_affine A x y (sub_nonneg.mpr hi)
  intro d hd
  rw [add_comm]
  apply lower_affine B x y lo
  intro e he
  rw [add_comm]
  exact low _ (hd.blend_fits he lo hi)

def atMost (L U L' U' : Table X) (r : ℝ) : Prop :=
  Transfer (fun _ _ => r) L U L' U' ∧ Transfer (fun _ _ => r) L' U' L U

private theorem blend_within (d e : Table X) (ab : a < b) (r : ℝ) :
    Within (fun _ _ => (b-a)*r) (blend a d e) (blend b d e) ↔
      Within (fun _ _ => r) d e := by
  have pos := sub_pos.mpr ab
  unfold Within blend
  constructor
  · intro h x y
    constructor
    · apply le_of_mul_le_mul_left _ pos
      linarith only [(h x y).1]
    apply le_of_mul_le_mul_left _ pos
    linarith only [(h x y).2]
  intro h x y
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (h x y).1 pos.le]
  linarith only [mul_le_mul_of_nonneg_left (h x y).2 pos.le]

/-- Transfer in both directions along the interpolated families scales
exactly with the length of the parameter interval. -/
theorem geodesic (A : Sharp L U) (B : Sharp L' U')
    (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (hr : 0 ≤ r) :
    atMost (blend a L L') (blend a U U') (blend b L L') (blend b U U') ((b-a)*r) ↔
      atMost L U L' U' r := by
  have left := A.blend_sharp B ha (ab.le.trans hb)
  have right := A.blend_sharp B (ha.trans ab.le) hb
  unfold atMost
  rw [hausdorff_iff left right (mul_nonneg (sub_nonneg.mpr ab.le) hr),
    hausdorff_iff A B hr,blend_within L L' ab,blend_within U U' ab]

end
end CompletionSets
