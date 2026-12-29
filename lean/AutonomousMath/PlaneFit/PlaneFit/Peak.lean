import PlaneFit.Credit
import PlaneFit.Span

/-! Height ranges and the choice of a sign for each part of a walk. -/
namespace PlaneFit
open Real
variable {V : Type*}

structure Control (r : V → V → ℝ) (h : V → ℝ) (τ : V → V → ℝ) : Prop where
  pos : ∀ i j, 0 < r i j
  sym : ∀ i j, r i j = r j i
  tri : ∀ i j k, r i k ≤ r i j + r j k
  diag : ∀ i j k, r i i ≤ r j k
  unit : ∀ i j, |τ i j| ≤ 1
  change : ∀ i j k l (R : ℝ), r i j ≤ R → r k l ≤ R → r i k ≤ R → r i l ≤ R →
    r j k ≤ R → r j l ≤ R →
    10000 * r i j < (h j - h i)^2 → 10000 * r k l < (h l - h k)^2 →
    τ i j ≠ τ k l → |h j - h i| * |h l - h k| ≤ 1600 * R

structure Peak (h : V → ℝ) (x : V) (l : Edges V) where
  i : V
  j : V
  left : i ∈ verts x l
  right : j ∈ verts x l
  cover : ∀ u ∈ verts x l, ∀ v ∈ verts x l, |h v - h u| ≤ |h j - h i|

theorem peak_exists (h : V → ℝ) (x : V) (l : Edges V) : Nonempty (Peak h x l) := by
  obtain ⟨i,a,j,b,t⟩ := verts_span h x l
  exact ⟨i,j,a,b,t⟩

variable {r τ : V → V → ℝ} {h : V → ℝ} {x y z : V} {a b l : Edges V}
variable (M : Control r h τ)

include M in
theorem Control.dist_le (p : Goes x y l) (e : l ≠ []) {i j : V}
    (hi : i ∈ verts x l) (hj : j ∈ verts x l) : r i j ≤ total r l := by
  by_cases d : i = j
  · subst j
    obtain ⟨⟨v,w⟩,u,rfl⟩ := List.exists_cons_of_ne_nil e
    rw [total_cons]
    exact (M.diag i v w).trans (le_add_of_nonneg_right (total_nn (fun _ _ => (M.pos _ _).le) _))
  · exact p.distance M.pos M.sym M.tri hi hj d

namespace Peak
noncomputable def height (P : Peak h x l) : ℝ := |h P.j - h P.i|

noncomputable def sign (P : Peak h x l) (r τ : V → V → ℝ) : ℝ :=
  if P.height ≤ 100*√(total r l) then 0 else τ P.i P.j

noncomputable def extra (P : Peak h x l) (r : V → V → ℝ) : ℝ :=
  if P.height ≤ 100*√(total r l) then 100*√(total r l) else 0

theorem extra_nn (P : Peak h x l) : 0 ≤ P.extra r := by
  unfold extra
  split <;> positivity

theorem bound (P : Peak h x l) (p : Goes x y l) :
    |h y - h x| ≤ P.height := P.cover _ List.mem_cons_self _ p.end_mem

include M in
theorem sign_le (P : Peak h x l) : |P.sign r τ| ≤ 1 := by
  unfold sign
  split
  · simp
  · exact M.unit _ _

theorem big_ne (P : Peak h x l) (big : 100*√(total r l) < P.height) : l ≠ [] := by
  rintro rfl
  have a := P.left
  have b := P.right
  simp [verts] at a b
  simp [height,a,b] at big

include M in
theorem strong (P : Peak h x l) (p : Goes x y l)
    (big : 100*√(total r l) < P.height) :
    10000 * r P.i P.j < (h P.j-h P.i)^2 := by
  have a := M.dist_le p (P.big_ne big) P.left P.right
  have b := pow_lt_pow_left₀ big (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [height,sq_abs] at b
  linarith only [a,b,sq_sqrt (total_nn (fun i j => (M.pos i j).le) l)]

end Peak
end PlaneFit
