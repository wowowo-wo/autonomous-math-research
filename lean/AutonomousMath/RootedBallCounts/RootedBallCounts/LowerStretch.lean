import RootedBallCounts.LowerGirth
import RootedBallCounts.LowerLift
import RootedBallCounts.LowerUniform

/-! Transfer an entire high-girth family to one deck at larger radii.
The number of vertices of the new graph is exactly m(3h+4). -/

namespace RootedBallCounts.Core
open SimpleGraph Caterpillar
open scoped Classical

variable {A : Type} {P : Core A}

theorem joined_of_connected (hp : P.bare.Connected) : P.Joined := by
  intro x y
  obtain ⟨p⟩ := hp.preconnected x y
  suffices ∀ {u v : A}, P.bare.Walk u v → ∃ w, P.read v w = u by
    exact this p.reverse
  intro u v q
  induction q with
  | nil => exact ⟨[],rfl⟩
  | cons e _ ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨c,hc⟩ := e.symm
    exact ⟨c::w,by rw [read,hw,hc]⟩

theorem span_condition {R t h : ℕ} (hr : R ≤ span h * t) :
    R + 2*(h+1) < span h * (t+1) := by
  rw [Nat.mul_add (span h) t 1,Nat.mul_one]
  unfold span at *
  omega

/-- Represent Hamiltonian cubic cores by
alternating colors along the even cycle and using a third for the matching.
The girth and the nonisomorphism assumption concern the uncolored graphs. -/
theorem transfer_family {K m t h R : ℕ} (hm : 0 < m) (P : Fin K → Core (Fin m))
    (hc : ∀ i, (P i).bare.Connected)
    (hg : ∀ i, 2*(t+1) < (P i).bare.girth)
    (hi : ∀ i j, ((P i).bare ≃g (P j).bare) → i = j)
    (hr : R ≤ (2*h+3)*t) :
    ∃ T : Fin K → SimpleGraph (Fin (m*(3*h+4))),
      (∀ i, (T i).Connected) ∧
      (∀ i x, (T i).degree x ≤ 3) ∧
      (∀ i j, SameGraphDeck R (T i) (T j)) ∧
      (∀ i j, (T i ≃g T j) → i = j) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have card : Fintype.card (Site (Fin m) h) = m*(3*h+4) := by
    rw [order,Fintype.card_fin,show 3*(h+1)+1 = 3*h+4 by omega]
  let T (i : Fin K) := ((P i).stretched h).overFin card
  let e (i : Fin K) : (P i).stretched h ≃g T i := ((P i).stretched h).overFinIso card
  have hj (i) := joined_of_connected (hc i)
  have hf (i) := (P i).free_of_girth (hg i)
  have hs : R + 2*(h+1) < span h * (t+1) := by
    apply span_condition
    rw [show span h = 2*h+3 by unfold span; omega]
    exact hr
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i
    exact (e i).connected_iff.mp ((P i).connected (hj i) h)
  · intro i x
    exact (e i).symm.degree_eq x ▸ (P i).degree_bound ((e i).symm x)
  · intro i j
    exact (SameGraphDeck.of_iso (e i).symm).trans
      ((equal_deck (hj i) (hj j) (hf i) (hf j) hs).trans (SameGraphDeck.of_iso (e j)))
  · intro i j f
    obtain ⟨g⟩ := recover (hj i) (hj j) (((e i).trans f).trans (e j).symm)
    exact hi i j g

end RootedBallCounts.Core
