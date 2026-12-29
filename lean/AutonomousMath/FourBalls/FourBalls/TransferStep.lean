import FourBalls.Basic

/-! # Transferring a center across one change of a pair sum -/

namespace FourBalls.Transfer

variable {X : Type*} [PseudoMetricSpace X]
  {a b c d : X} {p q r s P Q R S h e t : ℝ}

/-- Intermediate vectors can have a negative entry. The six pair inequalities
always hold, and we keep a center whenever all entries are nonnegative. -/
structure Stage (a b c d : X) (p q r s e : ℝ) : Prop where
  ab : dist a b ≤ p + q
  ac : dist a c ≤ p + r
  ad : dist a d ≤ p + s
  bc : dist b c ≤ q + r
  bd : dist b d ≤ q + s
  cd : dist c d ≤ r + s
  center : 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ s → ∃ x, Meets a b c d p q r s x e

theorem Stage.turn (v : Stage a b c d p q r s e) : Stage c d a b r s p q e := by
  refine ⟨v.cd, ?_, ?_, ?_, ?_, v.ab, ?_⟩
  · rw [dist_comm, add_comm]; exact v.ac
  · rw [dist_comm, add_comm]; exact v.bc
  · rw [dist_comm, add_comm]; exact v.ad
  · rw [dist_comm, add_comm]; exact v.bd
  intro hr hs hp hq
  obtain ⟨x,z⟩ := v.center hp hq hr hs
  exact ⟨x, z.xc, z.xd, z.xa, z.xb⟩

theorem Stage.swap23 (v : Stage a b c d p q r s e) : Stage a c b d p r q s e := by
  refine ⟨v.ac, v.ab, v.ad, ?_, v.cd, v.bd, ?_⟩
  · rw [dist_comm, add_comm]; exact v.bc
  intro hp hr hq hs
  obtain ⟨x,z⟩ := v.center hp hq hr hs
  exact ⟨x, z.xa, z.xc, z.xb, z.xd⟩

theorem Stage.swap24 (v : Stage a b c d p q r s e) : Stage a d c b p s r q e := by
  refine ⟨v.ad, v.ac, v.ab, ?_, ?_, ?_, ?_⟩
  · rw [dist_comm, add_comm]; exact v.cd
  · rw [dist_comm, add_comm]; exact v.bd
  · rw [dist_comm, add_comm]; exact v.bc
  intro hp hs hr hq
  obtain ⟨x,z⟩ := v.center hp hq hr hs
  exact ⟨x, z.xa, z.xd, z.xc, z.xb⟩

/-- Decrease two radii by the same amount and increase the opposite two.
When the preceding vector had a negative entry, a triple at the new
radii supplies a center without using an earlier one. -/
private theorem down (tri : Triple X h) (he : 0 ≤ e) (v : Stage a b c d p q r s e)
    (ht : 0 ≤ t) (ep : P = p - t) (eq : Q = q - t)
    (er : R = r + t) (es : S = s + t) (ab : dist a b ≤ P + Q) :
    Stage a b c d P Q R S (e + h) := by
  have ac : dist a c ≤ P + R := by linarith only [ep, er, v.ac]
  have ad : dist a d ≤ P + S := by linarith only [ep, es, v.ad]
  have bc : dist b c ≤ Q + R := by linarith only [eq, er, v.bc]
  have bd : dist b d ≤ Q + S := by linarith only [eq, es, v.bd]
  refine ⟨ab, ac, ad, bc, bd, by linarith only [er, es, ht, v.cd], ?_⟩
  intro hp hq hr hs
  by_cases cr : r < 0
  · obtain ⟨y,ya,yb,yc⟩ := tri a b c P Q R hp hq hr ab ac bc
    exact ⟨y, by linarith, by linarith, by linarith,
      by linarith [dist_triangle y c d, v.cd]⟩
  by_cases ds : s < 0
  · obtain ⟨y,ya,yb,yd⟩ := tri a b d P Q S hp hq hs ab ad bd
    have dc : dist d c ≤ r + s := by rw [dist_comm]; exact v.cd
    exact ⟨y, by linarith, by linarith, by linarith [dist_triangle y d c], by linarith⟩
  obtain ⟨x,z⟩ := v.center (by linarith) (by linarith) (le_of_not_gt cr) (le_of_not_gt ds)
  obtain ⟨y,yx,ya,yb⟩ := tri x a b t (P+e) (Q+e) ht (add_nonneg hp he)
    (add_nonneg hq he) (by linarith [z.xa]) (by linarith [z.xb]) (by linarith)
  exact ⟨y, by linarith, by linarith, by linarith [dist_triangle y x c, z.xc],
    by linarith [dist_triangle y x d, z.xd]⟩

theorem step (tri : Triple X h) (he : 0 ≤ e) (v : Stage a b c d p q r s e)
    (t : ℝ) (ep : P = p - t) (eq : Q = q - t) (er : R = r + t) (es : S = s + t)
    (ab : dist a b ≤ P + Q) (cd : dist c d ≤ R + S) :
    Stage a b c d P Q R S (e + h) := by
  rcases le_total 0 t with ht | ht
  · exact down tri he v ht ep eq er es ab
  exact (down tri he v.turn (neg_nonneg.mpr ht) (P := R) (Q := S) (R := P) (S := Q)
    (by linarith) (by linarith) (by linarith) (by linarith) cd).turn

end FourBalls.Transfer
