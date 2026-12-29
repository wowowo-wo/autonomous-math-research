import FourBalls.ExtractCenter

/-! # Extracting four points with a large sum of distances from every center -/

namespace FourBalls

variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X} {s h L : ℝ}

namespace Extraction

/-- Choose a shared point on the two arms leading to a pair of endpoints. -/
private theorem joint (tri : Triple X h) (hs : 0 ≤ s)
    (hb : 2*s ≤ dist x b) (hc : 2*s ≤ dist x c)
    (bc : dist b c ≤ dist x b + dist x c - 2*s) :
    ∃ p, dist p x ≤ s + h ∧ dist p b ≤ dist x b - s + h ∧
      dist p c ≤ dist x c - s + h :=
  tri x b c s (dist x b - s) (dist x c - s) hs (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

/-- Intersect the two balls at the shared points with the ball at the endpoint. -/
private theorem tip (tri : Triple X h) (hh : 0 ≤ h) (hs : 0 ≤ s)
    {p q : X} (hb : 2*s ≤ dist x b) (px : dist p x ≤ s + h) (qx : dist q x ≤ s + h)
    (pb : dist p b ≤ dist x b - s + h) (qb : dist q b ≤ dist x b - s + h) :
    ∃ y, dist y p ≤ s + 2*h ∧ dist y q ≤ s + 2*h ∧ dist y b ≤ dist x b - 2*s + h := by
  have pq : dist p q ≤ s + h + (s + h) := by
    have l := dist_triangle p x q
    rw [dist_comm x q] at l
    linarith
  obtain ⟨y,yp,yq,yb⟩ := tri p q b (s+h) (s+h) (dist x b - 2*s)
    (add_nonneg hs hh) (add_nonneg hs hh) (by linarith) pq (by linarith) (by linarith)
  exact ⟨y, by linarith, by linarith, yb⟩

private theorem through {p x y : X}
    (xp : dist x p ≤ s + 2*h) (yp : dist y p ≤ s + 2*h) :
    dist x y ≤ s + 2*h + (s + 2*h) := by
  have l := dist_triangle x p y
  rw [dist_comm p y] at l
  exact l.trans (add_le_add xp yp)

end Extraction

open Extraction

/-- A gap between the least distance sum and the largest pairing gives
a quadruple whose diameter bound is small compared with its radius. -/
theorem extract (tri : Triple X h) (hh : 0 ≤ h)
    (lower : ∀ y, L ≤ sumDist a b c d y) (near : sumDist a b c d x ≤ L + h)
    (hs : 0 ≤ s) (room : 2 * s + 6 * h ≤ L - pairing a b c d) :
    ∃ A B C D : X, Compatible A B C D (s + 2*h) (s + 2*h) (s + 2*h) (s + 2*h) ∧
      ∀ y, 6 * s - 16 * h ≤ sumDist A B C D y := by
  obtain ⟨A,cost,hb,hc,hd,bc,bd,cd⟩ := prepare tri hh lower near room
  obtain ⟨p,pa,pb,pc⟩ := joint tri hs hb hc bc
  obtain ⟨q,qa,qb,qd⟩ := joint tri hs hb hd bd
  obtain ⟨r,ra,rc,rd⟩ := joint tri hs hc hd cd
  obtain ⟨B,bp,bq,bb⟩ := tip tri hh hs hb pa qa pb qb
  obtain ⟨C,cp,cr,cc⟩ := tip tri hh hs hc pa ra pc rc
  obtain ⟨D,dq,dr,dd⟩ := tip tri hh hs hd qa ra qd rd
  refine ⟨A,B,C,D,?_,?_⟩
  · have zero : 0 ≤ s + 2*h := by linarith
    have ap : dist A p ≤ s + 2*h := by rw [dist_comm]; linarith
    have aq : dist A q ≤ s + 2*h := by rw [dist_comm]; linarith
    exact ⟨zero,zero,zero,zero,through ap bp,through ap cp,through aq dq,
      through bp cp,through bq dq,through cr dr⟩
  intro y
  have l := lower y
  unfold sumDist at l cost ⊢
  linarith only [l, cost, bb, cc, dd, dist_triangle y A a, dist_triangle y B b,
    dist_triangle y C c, dist_triangle y D d]

end FourBalls
