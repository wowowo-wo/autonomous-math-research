import FlowBits
import FlowVertex
import FlowLP
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bit lengths at optima of rational linear programs

A compact feasible region has a maximizing extreme point for every real
objective. Any such point solves a square subsystem of the rational
constraints, so its coordinate bounds depend only on the dimension and
the original inequalities.
-/

namespace FlowLP

open FlowBits FlowVertex FlowPacking Matrix

variable {D I : Type} [Fintype D] [Finite I] {L : ℕ}

/-- Number of magnitude bits in the reduced numerator and denominator,
with a separate sign for the numerator. -/
def Fits (L : ℕ) (q : D → ℚ) : Prop :=
  ∀ i, (q i).num.natAbs.size ≤ solutionBits (Fintype.card D) L ∧
    (q i).den.size ≤ solutionBits (Fintype.card D) L

theorem dot_pair (c : D → ℚ) (x : D → ℝ) :
    dot c x = pair x (fun j => (c j : ℝ)) := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Every vertex of the rational constraint set has a rational
representation of bounded size, even when the region is unbounded. -/
theorem extreme_bits (A : I → D → ℚ) (b : I → ℚ)
    (ha : ∀ i j, Small L (A i j)) (hb : ∀ i, Small L (b i))
    (x : D → ℝ) (hx : x ∈ Set.extremePoints ℝ {z | ∀ i, dot (A i) z ≤ b i}) :
    ∃ q : D → ℚ, (∀ i, x i = (q i : ℝ)) ∧ Fits L q := by
  classical
  let F (i : I) := form (fun j => (A i j : ℝ))
  have hF (i : I) (z : D → ℝ) : F i z = dot (A i) z := (dot_pair _ _).symm
  have hset : {z | ∀ i, dot (A i) z ≤ b i} = region F (fun i => (b i : ℝ)) := by
    ext z
    simp only [region, Set.mem_ofPred_eq, hF]
  rw [hset] at hx
  obtain ⟨c,_,hu⟩ := extreme_basis hx
  let B := (Matrix.of A).submatrix c id
  let M := B.map (fun a => (a : ℝ))
  have hr (i : D) (z : D → ℝ) : F (c i) z = (M *ᵥ z) i := hF _ _
  have hm : Function.Injective M.mulVec := by
    intro u v he
    have h : u - v + x = x := by
      apply (hu _).mp
      intro i
      rw [map_add, map_sub, hr i u, hr i v, he, sub_self, zero_add]
      exact (hu x).mpr rfl i
    exact sub_eq_zero.mp (add_right_cancel (h.trans (zero_add x).symm))
  have hd : B.det ≠ 0 := by
    have hd' : M.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hm)).ne_zero
    intro h
    apply hd'
    unfold M
    rw [← Rat.cast_det, h, Rat.cast_zero]
  apply basic_solution (Matrix.of A) b ha hb c hd x
  intro i
  exact (hr i x).symm.trans ((hu x).mpr rfl i)

/-- The objective coefficients may be arbitrary reals. The bit bound is
uniform over all objectives and all finite numbers of constraints. -/
theorem optimizer_bits (A : I → D → ℚ) (b : I → ℚ)
    (ha : ∀ i j, Small L (A i j)) (hb : ∀ i, Small L (b i))
    (hc : IsCompact {x | ∀ i, dot (A i) x ≤ b i})
    (hne : ∃ x, ∀ i, dot (A i) x ≤ b i) (r : D → ℝ) :
    ∃ q : D → ℚ, (∀ i, dot (A i) (fun j => q j) ≤ b i) ∧
      (∀ z, (∀ i, dot (A i) z ≤ b i) → pair z r ≤ pair (fun j => q j) r) ∧
      Fits L q := by
  obtain ⟨x,hx,hm⟩ := extreme_max hc hne r
  obtain ⟨q,hq,hs⟩ := extreme_bits A b ha hb x hx
  rw [funext hq] at hx hm
  exact ⟨q,hx.1,hm,hs⟩

/-- Rational-objective formulation using the same dot products as the
metric programs. -/
theorem dot_optimizer_bits (A : I → D → ℚ) (b : I → ℚ)
    (ha : ∀ i j, Small L (A i j)) (hb : ∀ i, Small L (b i))
    (hc : IsCompact {x | ∀ i, dot (A i) x ≤ b i})
    (hne : ∃ x, ∀ i, dot (A i) x ≤ b i) (r : D → ℚ) :
    ∃ q : D → ℚ, (∀ i, dot (A i) (fun j => q j) ≤ b i) ∧
      (∀ z, (∀ i, dot (A i) z ≤ b i) → dot r z ≤ dot r (fun j => q j)) ∧
      Fits L q := by
  obtain ⟨q,hq,hm,hs⟩ := optimizer_bits A b ha hb hc hne (fun j => (r j : ℝ))
  refine ⟨q,hq,?_,hs⟩
  intro z hz
  rw [dot_pair r, dot_pair r]
  exact hm z hz

#print axioms extreme_bits
#print axioms optimizer_bits
#print axioms dot_optimizer_bits

end FlowLP
