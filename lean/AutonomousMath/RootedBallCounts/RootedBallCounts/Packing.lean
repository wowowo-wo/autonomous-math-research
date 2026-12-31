import RootedBallCounts.Median

namespace RootedBallCounts
namespace Distances
variable {V : Type*} (G : Distances V)

/-- Membership in the union of eligible weighted median sets. -/
def Eligible (s : ℕ) (x : V) : Prop :=
  ∃ (a b c : V) (k : ℕ), (k = 5 ∨ k = 9) ∧
    G.d a b ≤ 10*s ∧ G.d b c ≤ 10*s ∧ G.d a c ≤ 10*s ∧
    G.Best k a b c x ∧ ∀ y, G.Best k a b c y →
      s ≤ 100000 * G.d y a ∧ s ≤ 100000 * G.d y b ∧ s ≤ 100000 * G.d y c

def Remote (s : ℕ) (p : V) : Prop :=
  ∀ x, G.Eligible s x → 100*s < G.d p x

variable [Fintype V] {G} {s L t : ℕ} {p : V}

theorem Remote.no_gap (hr : G.Remote s p) {a b c x : V} {k : ℕ}
    (hk : k = 5 ∨ k = 9) (ha : G.d p a ≤ 6*s)
    (hab : G.d a b ≤ 10*s) (hbc : G.d b c ≤ 10*s) (hac : G.d a c ≤ 10*s)
    (gap : ∀ u, u = a ∨ u = b ∨ u = c →
      100000 * G.cost k a b c x + (10+k)*s ≤ 100000 * G.cost k a b c u) :
    False := by
  obtain ⟨y, hy⟩ := G.best_exists k a b c
  have far (z : V) (hz : G.Best k a b c z) (u : V) (hu : u = a ∨ u = b ∨ u = c) :
      s ≤ 100000 * G.d z u := by
    have h := gap u hu
    have hu' := G.cost_lipschitz hk a b c u z
    rw [G.symm u z] at hu'
    have := hz x
    rcases hk with rfl | rfl <;> omega
  have rem := hr y ⟨a,b,c,k,hk,hab,hbc,hac,hy,fun z hz =>
    ⟨far z hz a (.inl rfl), far z hz b (.inr (.inl rfl)), far z hz c (.inr (.inr rfl))⟩⟩
  have bound := hy a
  unfold cost at bound
  rw [G.self] at bound
  have h := G.tri p a y
  rw [G.symm a y] at h
  rcases hk with rfl | rfl <;> omega

structure Arm (G : Distances V) (p : V) (L t : ℕ) (b u : V) : Prop where
  lo : L ≤ G.d p b
  hi : 100000 * G.d p b ≤ 100001 * L
  start : G.d p u = t
  finish : G.d p b = t + G.d u b

theorem Remote.spread (hr : G.Remote s p) (hs : s ≤ L) (_hL : L ≤ 6*s)
    (ht : 99*L ≤ 1000*t) (ht' : 10*t ≤ L)
    {b c u v : V} (hu : G.Arm p L t b u) (hv : G.Arm p L t c v)
    (hbc : L ≤ G.d b c) (hbc' : G.d b c ≤ 6*s) :
    17*t < 10*G.d u v := by
  rcases hu with ⟨hb, hb', hpu, hub⟩
  rcases hv with ⟨hc, hc', hpv, hvc⟩
  have hvb : 1000*L ≤ 1000*G.d v b + t := by
    by_contra h
    apply hr.no_gap (a := p) (b := b) (c := c) (x := v) (Or.inl rfl)
      (by rw [G.self]; omega) (by omega) (by omega) (by omega)
    intro y hy
    rw [G.symm p v] at hpv
    have bp := G.symm b p
    have cp := G.symm c p
    have cb := G.symm c b
    rcases hy with rfl | rfl | rfl <;> unfold cost <;> rw [G.self] <;> omega
  by_contra h
  have hbv := G.tri b p v
  rw [G.symm b p] at hbv
  apply hr.no_gap (a := p) (b := b) (c := v) (x := u) (Or.inr rfl)
    (by rw [G.self]; omega) (by omega) (by omega) (by omega)
  intro y hy
  have up := G.symm u p
  have bp := G.symm b p
  have vp := G.symm v p
  have bv := G.symm b v
  rcases hy with rfl | rfl | rfl <;> unfold cost <;> rw [G.self] <;> omega

/-- No remote vertex can be a corner of such a nearly equilateral quadruple. -/
theorem Remote.no_quad (hr : G.Remote s p) (hs : s ≤ L) (hL : L ≤ 6*s)
    (ht : 99*L ≤ 1000*t) (ht' : 10*t ≤ L)
    {b c e u v w : V} (hu : G.Arm p L t b u) (hv : G.Arm p L t c v)
    (hw : G.Arm p L t e w)
    (hbc : L ≤ G.d b c ∧ G.d b c ≤ 6*s)
    (hbe : L ≤ G.d b e ∧ G.d b e ≤ 6*s)
    (hce : L ≤ G.d c e ∧ G.d c e ≤ 6*s) : False := by
  have uv := hr.spread hs hL ht ht' hu hv hbc.1 hbc.2
  have uw := hr.spread hs hL ht ht' hu hw hbe.1 hbe.2
  have vw := hr.spread hs hL ht ht' hv hw hce.1 hce.2
  have pu := hu.start
  have pv := hv.start
  have pw := hw.start
  have up := G.symm u p
  have vp := G.symm v p
  apply hr.no_gap (a := u) (b := v) (c := w) (x := p) (Or.inl rfl)
    (by omega) (by have := G.tri u p v; omega)
    (by have := G.tri v p w; omega) (by have := G.tri u p w; omega)
  intro y hy
  have vu := G.symm v u
  have wu := G.symm w u
  have wv := G.symm w v
  rcases hy with rfl | rfl | rfl <;> unfold cost <;> rw [G.self] <;> omega

end Distances
end RootedBallCounts
