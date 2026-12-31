import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! Weighted medians in finite integer metrics. All weights are scaled by five. -/

namespace RootedBallCounts
variable {V W : Type*}

structure Distances (V : Type*) where
  d : V → V → ℕ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

namespace Distances
variable (G : Distances V)

def cost (k : ℕ) (a b c x : V) : ℕ :=
  5 * G.d x a + k * G.d x b + 5 * G.d x c

def Best (k : ℕ) (a b c x : V) : Prop :=
  ∀ y, G.cost k a b c x ≤ G.cost k a b c y

def NearBest (k : ℕ) (a b c z : V) (r : ℕ) : Prop :=
  (∃ x, G.Best k a b c x ∧ G.d z x = r) ∧
  ∀ y, G.Best k a b c y → r ≤ G.d z y

theorem best_exists [Fintype V] (k : ℕ) (a b c : V) : ∃ x, G.Best k a b c x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ (G.cost k a b c)
    ⟨a, Finset.mem_univ _⟩
  exact ⟨x, fun y => hx y (Finset.mem_univ _)⟩

theorem cost_lipschitz {k : ℕ} (hk : k = 5 ∨ k = 9) (a b c x y : V) :
    G.cost k a b c x ≤ G.cost k a b c y + (10+k) * G.d x y := by
  have := G.tri x y a
  have hb := G.tri x y b
  have hc := G.tri x y c
  unfold cost
  rcases hk with rfl | rfl <;> omega

/-- A chart need only dominate the ambient distance. Its three new terminals
are crossing points of geodesics from one nearest median to the old terminals. -/
theorem trim (H : Distances W) (i : W → V)
    (hdom : ∀ y t, G.d (i y) (i t) ≤ H.d y t)
    {k : ℕ} (hk : k = 5 ∨ k = 9) {a b c : V} {u v w x z : W}
    (ha : G.d (i x) a = H.d x u + G.d (i u) a)
    (hb : G.d (i x) b = H.d x v + G.d (i v) b)
    (hc : G.d (i x) c = H.d x w + G.d (i w) c)
    (hx : G.Best k a b c (i x))
    (hz : G.d (i z) (i x) = H.d z x)
    (hn : ∀ y, G.Best k a b c y → G.d (i z) (i x) ≤ G.d (i z) y) :
    H.Best k u v w x ∧ (∀ y, H.Best k u v w y → G.Best k a b c (i y)) ∧
    H.NearBest k u v w z (G.d (i z) (i x)) := by
  have compare (y : W) :
      G.cost k a b c (i y) + H.cost k u v w x ≤
      G.cost k a b c (i x) + H.cost k u v w y := by
    have step (t : W) (p : V) : G.d (i y) p ≤ H.d y t + G.d (i t) p :=
      (G.tri _ (i t) _).trans (Nat.add_le_add_right (hdom y t) _)
    have hu := step u a
    have hv := step v b
    have hw := step w c
    unfold cost
    rcases hk with rfl | rfl <;> omega
  have opt : H.Best k u v w x := by
    intro y
    have := compare y
    have h := hx (i y)
    omega
  have sub (y : W) (hy : H.Best k u v w y) : G.Best k a b c (i y) := by
    intro t
    have := compare y
    have h := hy x
    have ht := hx t
    omega
  exact ⟨opt, sub, ⟨x, opt, hz.symm⟩, fun y hy => (hn _ (sub y hy)).trans (hdom z y)⟩

end Distances
end RootedBallCounts
