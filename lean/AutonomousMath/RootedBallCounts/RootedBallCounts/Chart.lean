import RootedBallCounts.Remote

namespace RootedBallCounts
namespace Distances

variable {V W : Type*} {G : Distances V} {H : Distances W}
variable {s : ℕ}

/-- Ambient geodesics can be followed in a chart whenever the starting
radius plus their length is at most the chart radius. -/
structure Chart (G : Distances V) (H : Distances W) (s : ℕ) where
  i : W → V
  root : W
  dom : ∀ y z, G.d (i y) (i z) ≤ H.d y z
  lift : ∀ (x : W) (a : V), H.d root x + G.d (i x) a ≤ 10000*s →
    ∃ u, i u = a ∧ G.d (i x) a = H.d x u

/-- Intermediate values for distances along some geodesic. -/
theorem cross (geo : H.Geodesic) (x y p : W) (r : ℕ)
    (lo : H.d p x ≤ r) (hi : r ≤ H.d p y) :
    ∃ u, H.d p u = r ∧ H.d x y = H.d x u + H.d u y := by
  suffices ∀ n, ∀ a, H.d a y = n → H.d p a ≤ r →
      ∃ u, H.d p u = r ∧ H.d a y = H.d a u + H.d u y from this _ x rfl lo
  intro n
  induction n with
  | zero =>
    intro a ha hpa
    have := H.tri p a y
    exact ⟨a, by omega, by rw [H.self, zero_add]⟩
  | succ n ih =>
    intro a ha hpa
    by_cases eq : H.d p a = r
    · exact ⟨a, eq, by rw [H.self, zero_add]⟩
    obtain ⟨b, hab, hby⟩ := geo a y 1 (by omega)
    obtain ⟨u, hu, hbu⟩ := ih b (by omega) (by have := H.tri p a b; omega)
    exact ⟨u, hu, by have := H.tri a u y; have := H.tri a b u; omega⟩

namespace Chart
variable (C : Chart G H s)

theorem crossing (geo : H.Geodesic) {x p : W} {a : V} {r : ℕ}
    (hx : H.d C.root x ≤ 683*s) (ha : G.d (C.i x) a ≤ 40*s)
    (far : s ≤ 100000 * G.d (C.i x) a)
    (net : 1000000 * H.d p x ≤ s)
    (lo : s ≤ 400000*r) (hi : 200000*r ≤ s) :
    ∃ u, H.d p u = r ∧ G.d (C.i x) a = H.d x u + G.d (C.i u) a := by
  obtain ⟨y,rfl,he⟩ := C.lift x a (by omega)
  have px := H.symm x p
  have t := H.tri x p y
  obtain ⟨u,hu,e⟩ := cross geo x y p r (by omega) (by omega)
  have l := G.tri (C.i x) (C.i u) (C.i y)
  have l₁ := C.dom x u
  have l₂ := C.dom u y
  exact ⟨u,hu,by omega⟩

/-- The dictionary at a chart lists triples on one sphere per net point.
Every relevant distance to a global median set occurs as a distance to an
entire local median set, even if the global set has many nearest vertices. -/
theorem dictionary (geo : H.Geodesic) (hs : 10^7 ≤ s)
    (P : Finset W) (net : ∀ x, ∃ p ∈ P, 1000000 * H.d p x ≤ s)
    (r : W → ℕ) (sizes : ∀ p ∈ P, s ≤ 400000*r p ∧ 200000*r p ≤ s)
    {a b c : V} {k R : ℕ} {z : W}
    (hz : H.d C.root z ≤ 381*s) (hR : R ≤ 300*s+1)
    (hk : k = 5 ∨ k = 9) (hab : G.d a b ≤ 10*s) (hac : G.d a c ≤ 10*s)
    (far : ∀ y, G.Best k a b c y →
      s ≤ 100000 * G.d y a ∧ s ≤ 100000 * G.d y b ∧ s ≤ 100000 * G.d y c)
    (near : G.NearBest k a b c (C.i z) R) :
    ∃ p ∈ P, ∃ u v w, H.d p u = r p ∧ H.d p v = r p ∧ H.d p w = r p ∧
      H.NearBest k u v w z R := by
  obtain ⟨⟨x,hx,dx⟩,hn⟩ := near
  obtain ⟨x',rfl,dist⟩ := C.lift z x (by omega)
  have hxx : H.d C.root x' ≤ 683*s := by have := H.tri C.root z x'; omega
  obtain ⟨p,hp,np⟩ := net x'
  obtain ⟨lo,hi⟩ := sizes p hp
  obtain ⟨fa,fb,fc⟩ := far _ hx
  have bound := hx a
  unfold cost at bound
  rw [G.self] at bound
  have bounds : G.d (C.i x') a ≤ 40*s ∧ G.d (C.i x') b ≤ 40*s ∧ G.d (C.i x') c ≤ 40*s := by
    rcases hk with rfl | rfl <;> omega
  obtain ⟨u,hu,eu⟩ := C.crossing geo hxx bounds.1 fa np lo hi
  obtain ⟨v,hv,ev⟩ := C.crossing geo hxx bounds.2.1 fb np lo hi
  obtain ⟨w,hw,ew⟩ := C.crossing geo hxx bounds.2.2 fc np lo hi
  subst R
  exact ⟨p,hp,u,v,w,hu,hv,hw,(G.trim H C.i C.dom hk eu ev ew hx dist hn).2.2⟩

end Chart
end Distances
end RootedBallCounts
