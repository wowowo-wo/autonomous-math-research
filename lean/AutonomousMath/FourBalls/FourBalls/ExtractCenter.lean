import FourBalls.Basic

/-! # Choosing the first vertex of a nearly extremal tetrahedron -/

namespace FourBalls.Extraction
noncomputable section

variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X} {L s h : ℝ}

/-- Twice the tripod radius at the first point. -/
private def excess (x a b : X) : ℝ := dist x a + dist x b - dist a b

/-- Moving to an approximate tripod center makes one excess small and
increases the others at the distinguished endpoint by at most twice the error. -/
private theorem adjust (tri : Triple X h) (x a b : X) :
    ∃ y, excess y a b ≤ 2*h ∧
      (∀ c, excess y a c ≤ excess x a c + 2*h) ∧
      ∀ c d, sumDist a b c d y ≤ sumDist a b c d x + 4*h := by
  let r := excess x a b / 2
  have e : 2 * r = dist x a + dist x b - dist a b := by unfold r excess; linarith
  have nn : 0 ≤ r := by
    have l := dist_triangle a x b
    rw [dist_comm a x] at l
    linarith
  have ra : 0 ≤ dist x a - r := by linarith [dist_triangle x a b]
  have rb : 0 ≤ dist x b - r := by
    have l := dist_triangle x b a
    rw [dist_comm b a] at l
    linarith
  obtain ⟨y,yx,ya,yb⟩ := tri x a b r (dist x a - r) (dist x b - r)
    nn ra rb (by linarith) (by linarith) (by linarith)
  refine ⟨y, ?_, ?_, ?_⟩
  · unfold excess
    linarith
  · intro c
    unfold excess
    linarith [dist_triangle y x c]
  intro c d
  unfold sumDist
  linarith [dist_triangle y x c, dist_triangle y x d]

private theorem normalize (tri : Triple X h) (hh : 0 ≤ h)
    (near : sumDist a b c d x ≤ L + h) :
    ∃ z, sumDist a b c d z ≤ L + 13*h ∧
      excess z a b ≤ 6*h ∧ excess z a c ≤ 6*h ∧ excess z a d ≤ 6*h := by
  obtain ⟨u,ab,_,su⟩ := adjust tri x a b
  obtain ⟨v,ac,mv,sv⟩ := adjust tri u a c
  obtain ⟨z,ad,mz,sz⟩ := adjust tri v a d
  refine ⟨z, ?_, by linarith [mv b, mz b], by linarith [mz c], by linarith⟩
  have f := su c d
  have g := sv b d
  have k := sz b c
  unfold sumDist at near f g k ⊢
  linarith

/-- Keep the excess of the actual total over its lower bound in each
pair estimate. This pays for the same excess when bounding a single radius. -/
private theorem radii (lower : ∀ y, L ≤ sumDist a b c d y)
    (room : 2 * s + 6 * h ≤ L - pairing a b c d)
    (ab : excess x a b ≤ 6*h) (ac : excess x a c ≤ 6*h) (ad : excess x a d ≤ 6*h) :
    2*s ≤ dist x b ∧ 2*s ≤ dist x c ∧ 2*s ≤ dist x d ∧
    dist b c ≤ dist x b + dist x c - 2*s ∧
    dist b d ≤ dist x b + dist x d - 2*s ∧
    dist c d ≤ dist x c + dist x d - 2*s := by
  let S := sumDist a b c d x
  have S0 : L ≤ S := lower x
  have pairs : (dist a b + dist c d ≤ L - 2*s - 6*h) ∧
      (dist a c + dist b d ≤ L - 2*s - 6*h) ∧
      dist a d + dist b c ≤ L - 2*s - 6*h := by
    have l : pairing a b c d ≤ L - 2*s - 6*h := by linarith
    simpa only [pairing, max_le_iff] using l
  have bc : dist b c ≤ dist x b + dist x c - 2*s - (S-L) := by
    unfold S sumDist
    unfold excess at ad
    linarith only [ad, pairs.2.2]
  have bd : dist b d ≤ dist x b + dist x d - 2*s - (S-L) := by
    unfold S sumDist
    unfold excess at ac
    linarith only [ac, pairs.2.1]
  have cd : dist c d ≤ dist x c + dist x d - 2*s - (S-L) := by
    unfold S sumDist
    unfold excess at ab
    linarith only [ab, pairs.1]
  refine ⟨?_, ?_, ?_, by linarith only [bc,S0], by linarith only [bd,S0],
    by linarith only [cd,S0]⟩
  · have l := lower b
    simp only [sumDist, dist_self] at l
    have ba := dist_triangle b x a
    rw [dist_comm b x] at ba
    unfold S sumDist at bc bd S0
    linarith only [l,ba,bc,bd,S0]
  · have l := lower c
    simp only [sumDist, dist_self, dist_comm c b] at l
    have ca := dist_triangle c x a
    rw [dist_comm c x] at ca
    unfold S sumDist at bc cd S0
    linarith only [l,ca,bc,cd,S0]
  · have l := lower d
    simp only [sumDist, dist_self, dist_comm d b, dist_comm d c] at l
    have da := dist_triangle d x a
    rw [dist_comm d x] at da
    unfold S sumDist at bd cd S0
    linarith only [l,da,bd,cd,S0]

theorem prepare (tri : Triple X h) (hh : 0 ≤ h)
    (lower : ∀ y, L ≤ sumDist a b c d y) (near : sumDist a b c d x ≤ L + h)
    (room : 2 * s + 6 * h ≤ L - pairing a b c d) :
    ∃ z, sumDist a b c d z ≤ L + 13*h ∧
      2*s ≤ dist z b ∧ 2*s ≤ dist z c ∧ 2*s ≤ dist z d ∧
      dist b c ≤ dist z b + dist z c - 2*s ∧
      dist b d ≤ dist z b + dist z d - 2*s ∧
      dist c d ≤ dist z c + dist z d - 2*s := by
  obtain ⟨z,cost,ab,ac,ad⟩ := normalize tri hh near
  exact ⟨z,cost,radii lower room ab ac ad⟩

end
end FourBalls.Extraction
