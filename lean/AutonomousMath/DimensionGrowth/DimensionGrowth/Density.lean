import DimensionGrowth.Reduction
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Set.Finite.Basic

/-! The small-density direction of the infinite-palette theorem. -/

namespace DimensionGrowth

open Cardinal

universe u

/-- At every positive scale there is a uniformly bounded cover
meeting each closed ball of that radius in only finitely many members. -/
def WeakParacompact (X : Type u) [MetricSpace X] : Prop :=
  ∀ s : ℝ, 0 < s → ∃ (I : Type u) (C : I → Set X) (D : ℝ),
    (∀ x, ∃ i, x ∈ C i) ∧
    (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ D) ∧
    ∀ x, {i | ∃ y, y ∈ Metric.closedBall x s ∧ y ∈ C i}.Finite

/-- A single dense set below the countable supremum of the power
tower suffices at every scale. -/
theorem density_upper {X : Type u} [MetricSpace X]
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (hp : WeakParacompact X)
    {Z : Set X} (hz : Dense Z) (hZ : #Z < ⨆ n : ℕ, iterPow κ n) :
    ∀ r : ℝ, 0 < r → ∃ (D : ℝ) (c : X → κ.out), BoundedColoring r D c := by
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hZ
  intro r hr
  let s := ((n : ℝ) + 1) * r
  have hs : 0 < s := mul_pos
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) hr
  obtain ⟨I, C, D, cover, diam, localFin⟩ := hp (s + 1) (add_pos hs zero_lt_one)
  -- Use a label only if it was selected by a point of the dense set.
  choose a ha using (fun z : Z => cover z.val)
  have near (x : X) : ∃ z : Z, dist x z.val < 1 := by
    obtain ⟨y, hy, hxy⟩ := hz.exists_dist_lt x (zero_lt_one : (0 : ℝ) < 1)
    exact ⟨⟨y, hy⟩, hxy⟩
  choose z hz' using near
  let f : X → Set.range a := fun x => ⟨a (z x), z x, rfl⟩
  have size : #(Set.range a) ≤ iterPow κ n := mk_range_le.trans hn.le
  have finiteLabels (x : X) : (f '' Metric.closedBall x s).Finite := by
    refine Set.Finite.of_injOn (f := fun i : Set.range a => i.val)
      ?_ (fun _ _ _ _ h => Subtype.ext h) (localFin x)
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(z y).val, Metric.mem_closedBall'.mpr ?_, ha (z y)⟩
    exact (dist_triangle x y (z y).val).trans
      (add_le_add (Metric.mem_closedBall'.mp hy) (hz' y).le)
  obtain ⟨c, hc⟩ := reduce_iter κ hk n hr f size finiteLabels
  refine ⟨1 + (D + 1), c, ?_⟩
  intro x y path
  have same : f x = f y := by
    induction path with
    | refl => rfl
    | @tail u v _ h ih => exact ih.trans (hc u v h.1 h.2)
  have eq : a (z x) = a (z y) := congrArg Subtype.val same
  have mem : (z y).val ∈ C (a (z x)) := by
    rw [eq]
    exact ha (z y)
  have mid := diam _ _ (ha (z x)) _ mem
  have last : dist (z y).val y ≤ 1 := by
    rw [dist_comm]
    exact (hz' y).le
  exact (dist_triangle x (z x).val y).trans
    (add_le_add (hz' x).le ((dist_triangle (z x).val (z y).val y).trans
      (add_le_add mid last)))

end DimensionGrowth
