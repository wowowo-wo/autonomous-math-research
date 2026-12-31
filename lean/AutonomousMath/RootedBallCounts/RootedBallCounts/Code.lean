import RootedBallCounts.Atlas
import RootedBallCounts.UpperFull

namespace RootedBallCounts
namespace Distances
open Finset Encoding Carving
noncomputable section
open scoped Classical

variable {D : Type} {W : D → Type} [∀ d, Fintype (W d)]
variable {V X : Type} [Fintype V] {s q : ℕ}
variable {H : ∀ d, Distances (W d)}
variable (G : X → Distances V)

def edges (i : X) (x y : V) := (G i).d x y = 1

def Different : Prop := ∀ i j,
  (∃ w : V ≃ V, ∀ x y, edges G i x y ↔ edges G j (w x) (w y)) → i = j

theorem code (diff : Different G) (i : X) (base : V)
    (size : ∀ d, Fintype.card (W d) ≤ Fintype.card V)
    (A : Atlas H s q) (P : (G i).Plan s) (O : ∀ p, Observation H (G i) s p)
    (hs : 1 ≤ s) (hq : 2 * budget (Fintype.card V) s ≤ q)
    (is js : List ℕ)
    (le : is.length = (P.early (A.many (types P base q O))).length)
    (ll : js.length = P.late.length)
    (va : ∀ a ∈ is, a < s) (vb : ∀ b ∈ js, b < s+1) :
    let us := cuts (P.early (A.many (types P base q O))) is
    let vs := cuts P.late js
    (∃ d, full H (edges G) d = some i) ∨
    ((∀ y, ∃ U ∈ us ++ vs, y ∈ U) ∧
     available (readers H A.pos (Fintype.card V)) (G i).unit us vs (edges G i)) := by
  let a := types P base q O
  let R := A.allow a
  let obs := fun j => O (selected P base q j)
  have count : is.length ≤ q := by
    have := P.lenA
    simp only [Plan.early,List.length_map,List.length_attach] at le
    omega
  obtain ⟨f,hf⟩ := padded R (A.range a) (A.many a) is count va
  let h : Header D q s := (a,f)
  let F : ∀ j : Fin q, Chart (G i) (H (h.1 j)) s := fun j => (obs j).chart
  let us := cuts (P.early (A.many a)) is
  let vs := cuts P.late js
  have close (x : V) : ∃ j : Fin q, j.val = owner (us ++ vs) x ∧
      (G i).d ((F j).i (F j).root) x ≤ 380*s := by
    obtain ⟨j,e,d⟩ := center_index P base hq R (A.range a) (A.many a) is js le ll va vb x
    refine ⟨j,e,?_⟩
    change (G i).d ((obs j).chart.i (obs j).chart.root) x ≤ 380*s
    rw [(obs j).root]
    exact d
  have test (j : Fin q) (z : W (h.1 j)) (hz : (H (h.1 j)).d (F j).root z ≤ 381*s)
      (split : ∃ u ∈ us, splitAtBall (↑((G i).unit ((F j).i z))) u) : z ∈ A.pos h j := by
    obtain ⟨p,m,l,hl,d⟩ := P.short (A.many a) split
    exact A.test h j (F j) m (radii_mem (lt_of_lt_of_le (va l hl) (A.many a)))
      (hf l hl) hz d
  exact (alternative H A.pos (edges G) diff i size A.cap (G i).unit us vs h F
    (fun j => (obs j).inj) (fun j => (obs j).edge) (fun _ _ h => h) hs close test).imp_right
      (fun data => ⟨P.covered (A.many a) (A.range a) le ll va,data⟩)

end
end Distances
end RootedBallCounts
