import RootedBallCounts.LowerPaths
import RootedBallCounts.LowerGraph

/-! Transfer of rooted induced balls through odd subdivisions. -/

namespace RootedBallCounts.Core
open SimpleGraph Caterpillar

variable {A : Type} {P Q : Core A} {h n t R : ℕ} {a b : A} {e : Equiv.Perm A}

def lift (e : Equiv.Perm A) (h : ℕ) : Equiv.Perm (Site A h) :=
  Equiv.prodCongr e (Equiv.refl _)

theorem adjacency {x y : Site A h} (hx : P.Reached a n x) (hc : Chart P Q a b t e)
    (hs : n + 2*(h+1) < span h * t) :
    (Q.stretched h).Adj (lift e h x) (lift e h y) ↔ (P.stretched h).Adj x y := by
  change (e x.1 = e y.1 ∧ Inside x.2 y.2 ∨ ∃ c, x.2 = tip h c ∧ y.2 = tip h c ∧
    e y.1 = Q.next (e x.1) c) ↔ P.link x y
  simp only [link, ← hx.commute hc hs,e.injective.eq_iff]

theorem lift_walk {x y : Site A h} (p : (P.stretched h).Walk x y)
    (hx : P.Reached a n x) (hc : Chart P Q a b t e)
    (hs : n + p.length + 2*(h+1) < span h * t) :
    ∃ q : (Q.stretched h).Walk (lift e h x) (lift e h y), q.length = p.length := by
  induction p generalizing n with
  | nil => exact ⟨.nil,rfl⟩
  | cons he p ih =>
    rw [Walk.length_cons] at hs
    obtain ⟨q,hq⟩ := ih (hx.step he) (by omega)
    exact ⟨.cons ((adjacency hx hc (by omega)).mpr he) q,
      by rw [Walk.length_cons, Walk.length_cons,hq]⟩

theorem maps_ball [Nonempty A] (hj : P.Joined)
    {x y : Site A h} (hc : Chart P Q x.1 b t e)
    (hs : R + 2*(h+1) < span h * t) (hy : (P.stretched h).dist x y ≤ R) :
    (Q.stretched h).dist (lift e h x) (lift e h y) ≤ R := by
  obtain ⟨p,hp⟩ := (P.connected hj h).exists_walk_length_eq_dist x y
  obtain ⟨q,hq⟩ := lift_walk p (initial _ x) hc (by omega)
  exact (dist_le q).trans (by omega)

theorem balls_match [Nonempty A] (hp : P.Joined) (hq : Q.Joined)
    {x y : Site A h} (hc : Chart P Q x.1 x.1 t e)
    (hs : R + 2*(h+1) < span h * t) :
    (P.stretched h).dist x y ≤ R ↔ (Q.stretched h).dist x (lift e h y) ≤ R := by
  have h₁ : lift e h x = x := Prod.ext hc.center rfl
  have h₂ : lift e.symm h x = x := Prod.ext hc.symm.center rfl
  constructor
  · intro hy
    have := maps_ball hp hc hs hy
    rwa [h₁] at this
  · intro hy
    have := maps_ball hq hc.symm hs hy
    rwa [h₂,show lift e.symm h (lift e h y) = y from (lift e h).symm_apply_apply _] at this

/-- Equal rooted induced-ball multisets. In fact one can match every site
with the site of the same coordinates in the other graph. -/
theorem equal_deck [Nonempty A] [Finite A] (hp : P.Joined) (hq : Q.Joined)
    (fp : P.Free t) (fq : Q.Free t) (hs : R + 2*(h+1) < span h * t) :
    SameGraphDeck R (P.stretched h) (Q.stretched h) := by
  refine ⟨Equiv.refl _, fun x => ?_⟩
  obtain ⟨e,hc⟩ := chart_exists P Q fp fq x.1 x.1
  let f : {y // (P.stretched h).dist x y ≤ R} ≃ {y // (Q.stretched h).dist x y ≤ R} :=
    (lift e h).subtypeEquiv (fun _ => balls_match hp hq hc hs)
  refine ⟨⟨f,?_⟩,?_⟩
  · intro u v
    obtain ⟨p,hp'⟩ := (P.connected hp h).exists_walk_length_eq_dist x u.val
    have hu : (P.stretched h).dist x u.val ≤ R := u.property
    exact adjacency (y := v.val) (reached p) hc (by omega)
  · exact Subtype.ext (show lift e h x = x from Prod.ext hc.center rfl)

end RootedBallCounts.Core
