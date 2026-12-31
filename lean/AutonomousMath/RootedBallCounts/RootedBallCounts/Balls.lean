import RootedBallCounts.Counting

namespace RootedBallCounts
namespace Distances

variable {V W : Type} {G : Distances V} {H : Distances W} {R : ℕ} {p : V} {r : W}

/-- An isomorphism to the induced graph on a radius-R ball, preserving the
root. No equality of intrinsic and ambient distances is assumed. -/
structure BallCopy (H : Distances W) (r : W) (G : Distances V) (p : V) (R : ℕ) where
  i : W → V
  root : i r = p
  inj : Function.Injective i
  range : ∀ x, G.d p x ≤ R ↔ ∃ u, i u = x
  edge : ∀ u v, H.d u v = 1 ↔ G.d (i u) (i v) = 1

theorem nonexpanding (geo : H.Geodesic) (sep : H.Separated)
    (f : W → V) (edge : ∀ u v, H.d u v = 1 → G.d (f u) (f v) = 1)
    (x y : W) : G.d (f x) (f y) ≤ H.d x y := by
  generalize eq : H.d x y = n
  induction n generalizing x with
  | zero => rw [sep _ _ eq,G.self]
  | succ n ih =>
    obtain ⟨u,e,t⟩ := geo x y 1 (by omega)
    have l := ih u (by omega)
    have h := G.tri (f x) (f u) (f y)
    rw [edge _ _ e] at h
    omega

namespace BallCopy

variable (C : BallCopy H r G p R)

theorem inside (geo : G.Geodesic) (sep : G.Separated)
    (x : W) (a : V) (h : G.d p (C.i x) + G.d (C.i x) a ≤ R) :
    ∃ y, C.i y = a ∧ H.d x y ≤ G.d (C.i x) a := by
  generalize eq : G.d (C.i x) a = n at *
  induction n generalizing x with
  | zero => exact ⟨x,sep _ _ eq,le_of_eq (H.self _)⟩
  | succ n ih =>
    obtain ⟨u,e,t⟩ := geo (C.i x) a 1 (by omega)
    have d := G.tri p (C.i x) u
    obtain ⟨z,rfl⟩ := (C.range u).mp (by omega)
    obtain ⟨y,hy,l⟩ := ih z (by omega) (by omega)
    have t' := H.tri x z y
    rw [(C.edge _ _).mpr e] at t'
    exact ⟨y,hy,by omega⟩

def chart (geo : G.Geodesic) (sep : G.Separated)
    (gh : H.Geodesic) (sh : H.Separated) {s : ℕ} (scale : 10000*s ≤ R) :
    Chart G H s where
  i := C.i
  root := r
  dom := nonexpanding gh sh C.i (fun u v => (C.edge u v).mp)
  lift := by
    intro x a h
    have dom := nonexpanding gh sh C.i (G := G) (fun u v => (C.edge u v).mp)
    have d := dom r x
    rw [C.root] at d
    obtain ⟨y,rfl,le⟩ := C.inside geo sep x a (by omega)
    exact ⟨y,rfl,le_antisymm (dom _ _) le⟩

end BallCopy

variable {D : Type} {Z : D → Type} {K : ∀ d, Distances (Z d)} {root : ∀ d, Z d}

/-- Realization of a support list. There is no prescribed multiplicity. -/
def Listed (K : ∀ d, Distances (Z d)) (root : ∀ d, Z d) (R : ℕ) (G : Distances V) :=
  ∀ p, ∃ d, Nonempty (BallCopy (K d) (root d) G p R)

theorem Listed.observed (h : Listed K root R G) (geo : G.Geodesic) (sep : G.Separated)
    (gh : ∀ d, (K d).Geodesic) (sh : ∀ d, (K d).Separated) {s : ℕ} (scale : 10000*s ≤ R)
    (p : V) : Nonempty (Observation K G s p) := by
  obtain ⟨d,⟨C⟩⟩ := h p
  exact ⟨⟨d,C.chart geo sep (gh d) (sh d) scale,C.root,C.inj,C.edge⟩⟩

end Distances
end RootedBallCounts
