import OrbitRadius.GroupDecoration
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Basic.Finite.Prod

namespace OrbitRadius.GroupDecoration
variable {G : Type} [Group G] [Finite G] [Nontrivial G]

theorem spec_exists (m : Mat G)
    (inv : ∀ a x y, m.d (a*x) (a*y) = m.d x y)
    (invRight : ∀ a x y, m.d (x*a) (y*a) = m.d x y) :
    Nonempty (Spec m) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne G
  let D := {p : G × G // p.1 ≠ p.2}
  let _ : Nonempty D := ⟨⟨(a,b),hab⟩⟩
  obtain ⟨p,hp⟩ := Finite.exists_min (fun z : D => m.d z.val.1 z.val.2)
  obtain ⟨q,hq⟩ := Finite.exists_max (fun z : G × G => m.d z.1 z.2)
  let ε := m.d p.val.1 p.val.2 / 2
  let C := m.d q.1 q.2 + 1
  have ep : 0 < ε := half_pos (m.pos p.property)
  have low (x y : G) (h : x ≠ y) : ε < m.d x y :=
    (half_lt_self (m.pos p.property)).trans_le (hp ⟨(x,y),h⟩)
  have high (x y : G) : m.d x y < C :=
    (hq (x,y)).trans_lt (lt_add_one _)
  let _ : Fintype G := Fintype.ofFinite G
  let e := Fintype.equivFin G
  let N : ℝ := Fintype.card G
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have den : 0 < 2*(N+1) := by linarith
  let tag (x : G) : ℝ := ε * ((e x).val / (2*(N+1)))
  refine ⟨⟨inv,invRight,ε,C,ep,(low a b hab).trans (high a b),low,high,tag,?_,?_⟩⟩
  · intro x y h
    unfold tag at h
    apply e.injective
    apply Fin.ext
    exact Nat.cast_injective ((div_left_inj₀ den.ne').mp (mul_left_cancel₀ ep.ne' h))
  intro x
  have hx : ((e x).val : ℝ) < N := Nat.cast_lt.mpr (e x).isLt
  have ht : (e x).val / (2*(N+1)) ≤ (1/2 : ℝ) := (div_le_iff₀ den).mpr (by linarith)
  exact ⟨mul_nonneg ep.le (div_nonneg (Nat.cast_nonneg _) den.le),
    (mul_le_mul_of_nonneg_left ht ep.le).trans_eq (by rw [← mul_div_assoc,mul_one])⟩

theorem realization (m : Mat G)
    (inv : ∀ a x y, m.d (a*x) (a*y) = m.d x y)
    (invRight : ∀ a x y, m.d (x*a) (y*a) = m.d x y) :
    ∃ d : Mat (Bool × G),
      (∀ a, Iso d (shift a)) ∧
      (∀ g, Iso d g → ∃! a, g = shift a) ∧
      (∀ a b : G, shift (a*b) = (shift b).trans (shift a)) ∧
      (∀ a b : G, (∀ p, d.d (shift a p) (shift b p) ≤ m.d a b) ∧
        ∀ x, d.d (shift a (false,x)) (shift b (false,x)) = m.d a b) := by
  obtain ⟨s⟩ := spec_exists m inv invRight
  exact ⟨s.metric,s.shift_iso,fun _ hg => s.full hg,shift_mul,
    fun a b => ⟨(s.threshold a b _).mpr le_rfl,s.displacement a b⟩⟩

end OrbitRadius.GroupDecoration
