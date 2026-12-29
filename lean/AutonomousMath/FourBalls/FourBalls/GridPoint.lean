import FourBalls.GridStage

/-! # Constructing a point of the next grid layer -/

namespace FourBalls.Grid
variable {X : Type*} [PseudoMetricSpace X] {a b c d : X}
  {s l E F h : ℝ} {f : Map X} {q n : ℕ}

/-- There are always three constraints, one for each coordinate. A
positive coordinate contributes its predecessor, a zero one its corner. -/
theorem point (tri : Triple X h) (hh : 0 ≤ h)
    (corners : Compatible a b c d (s + 2*h) (s + 2*h) (s + 2*h) (s + 2*h))
    (hl : 0 ≤ l) (side : (q:ℝ) * l = s) (he : 0 ≤ E) (hf : 4*h ≤ F)
    (old : Layer a b c d s l E F q n f)
    {i j k : ℕ} (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) (level : i+j+k = n+1) :
    ∃ v, Fit a b c d s l (E+h) (F+(E+h)) f i j k v := by
  have x0 : 0 ≤ (i:ℝ) * l := mul_nonneg (Nat.cast_nonneg i) hl
  have y0 : 0 ≤ (j:ℝ) * l := mul_nonneg (Nat.cast_nonneg j) hl
  have z0 : 0 ≤ (k:ℝ) * l := mul_nonneg (Nat.cast_nonneg k) hl
  have xs : (i:ℝ) * l ≤ s := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hl).trans_eq side
  have ys : (j:ℝ) * l ≤ s := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hl).trans_eq side
  have zs : (k:ℝ) * l ≤ s := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hl).trans_eq side
  have px (ip : 0 < i) := old (i-1) j k (by omega) hj hk (by omega)
  have py (jp : 0 < j) := old i (j-1) k hi (by omega) hk (by omega)
  have pz (kp : 0 < k) := old i j (k-1) hi hj (by omega) (by omega)
  let B := 2*s+i*l-j*l-k*l
  let C := 2*s+j*l-i*l-k*l
  let D := 2*s+k*l-i*l-j*l
  have bc : dist (source i b (f (i-1) j k)) (source j c (f i (j-1) k)) ≤
      radius i (B+F) (l+E) + radius j (C+F) (l+E) := by
    unfold B C
    apply pair (f (i-1) (j-1) k)
    · linarith only [corners.bc, zs, hf, hh]
    · intro ip
      linarith only [(px ip).label.xc, back ip l, he]
    · intro jp
      linarith only [(py jp).label.xb, back jp l, he]
    · exact fun ip jp => (px ip).py jp
    · exact fun ip jp => (py jp).px ip
  have bd : dist (source i b (f (i-1) j k)) (source k d (f i j (k-1))) ≤
      radius i (B+F) (l+E) + radius k (D+F) (l+E) := by
    unfold B D
    apply pair (f (i-1) j (k-1))
    · linarith only [corners.bd, ys, hf, hh]
    · intro ip
      linarith only [(px ip).label.xd, back ip l, he]
    · intro kp
      linarith only [(pz kp).label.xb, back kp l, he]
    · exact fun ip kp => (px ip).pz kp
    · exact fun ip kp => (pz kp).px ip
  have cd : dist (source j c (f i (j-1) k)) (source k d (f i j (k-1))) ≤
      radius j (C+F) (l+E) + radius k (D+F) (l+E) := by
    unfold C D
    apply pair (f i (j-1) (k-1))
    · linarith only [corners.cd, xs, hf, hh]
    · intro jp
      linarith only [(py jp).label.xd, back jp l, he]
    · intro kp
      linarith only [(pz kp).label.xc, back kp l, he]
    · exact fun jp kp => (py jp).pz kp
    · exact fun jp kp => (pz kp).py jp
  have b0 : 0 ≤ B+F := by unfold B; linarith only [x0, ys, zs, hf, hh]
  have c0 : 0 ≤ C+F := by unfold C; linarith only [y0, xs, zs, hf, hh]
  have d0 : 0 ≤ D+F := by unfold D; linarith only [z0, xs, ys, hf, hh]
  have e0 := add_nonneg hl he
  obtain ⟨v,vx,vy,vz⟩ := tri _ _ _ _ _ _
    (radius_nn i b0 e0) (radius_nn j c0 e0) (radius_nn k d0 e0) bc bd cd
  refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have pos : 0 < i ∨ 0 < j ∨ 0 < k := by omega
    rcases pos with ip | jp | kp
    · exact first vx ip (by linarith only [(px ip).label.xa, back ip l])
    · exact first vy jp (by linarith only [(py jp).label.xa, back jp l])
    · exact first vz kp (by linarith only [(pz kp).label.xa, back kp l])
  · apply label he vx
    intro ip
    unfold B
    linarith only [(px ip).label.xb, back ip l]
  · apply label he vy
    intro jp
    unfold C
    linarith only [(py jp).label.xc, back jp l]
  · apply label he vz
    intro kp
    unfold D
    linarith only [(pz kp).label.xd, back kp l]
  · intro ip
    rw [← add_assoc]
    exact edge vx ip
  · intro jp
    rw [← add_assoc]
    exact edge vy jp
  · intro kp
    rw [← add_assoc]
    exact edge vz kp

end FourBalls.Grid
